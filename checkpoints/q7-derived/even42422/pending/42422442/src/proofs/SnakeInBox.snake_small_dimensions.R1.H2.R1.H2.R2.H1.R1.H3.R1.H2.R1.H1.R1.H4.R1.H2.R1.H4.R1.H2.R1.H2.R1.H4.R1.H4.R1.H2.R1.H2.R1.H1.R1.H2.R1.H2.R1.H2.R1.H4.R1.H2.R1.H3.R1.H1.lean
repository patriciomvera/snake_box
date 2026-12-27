import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s37664 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506479) (lf 1153035863883120662) (lf 57349)) (node (lf 532497) (lf 1008922871206674499) (lf 532497) (lf 532497)) (node (lf 4362592313) (lf 954858784151945262) (lf 4362592313) (lf 4362592313)) (node (lf 1925351) (lf 828737101985349640) (lf 1925351) (lf 1925351))) (node (node (lf 40133852209159) (lf 3490135) (lf 1153055656032239652) (lf 40133852209159)) (node (lf 3154485291) (lf 7896071233846752313360) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 85221547401228) (lf 1679437) (lf 1679437)) (node (lf 8389501005) (lf 882782497342357516) (lf 8389501005) (lf 8389501005))) (node (node (lf 783705509597364358) (lf 1008885487811190800) (lf 1099008059235991600) (lf 783705509597364358)) (node (lf 3557187603) (lf 918839882200645656) (lf 3557187603) (lf 3557187603)) (node (lf 15034097868) (lf 891797948437413910) (lf 15034097868) (lf 15034097868)) (node (lf 1103514964915290292) (lf 7674674275065304383502) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 17044108140563) (lf 918841537910636588) (lf 8781695123058330501190) (lf 17044108140563)) (node (lf 4362543159) (lf 1008893184392675358) (lf 4362543159) (lf 4362543159)) (node (lf 778323) (lf 140751448268880) (lf 778323) (lf 778323)) (node (lf 3293443) (lf 9002893894868871446548) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335443) (lf 3277113) (lf 7674593222366639472676) (lf 1335443)) (node (lf 10773348927599370608674) (lf 79169669234704) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1614019) (lf 1135006070465953844) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 8560172030501967134728) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476787339) (lf 3342691) (lf 9076689888258703278118) (lf 11476787339)) (node (lf 59926403915789) (lf 9298167898639304491024) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 1071941932593037320) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413527748780) (lf 1153029266142167052) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 26939175837705) (lf 107215269134360) (lf 9076689898154307928120) (lf 26939175837705)) (node (lf 93089501971846011145191444) (lf 1135019264605519896) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 51132995510293) (lf 91269867372582) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986913385) (lf 9076734911060837531662) (lf 7986913385) (lf 7986913385))) (node (node (lf 118208171532423) (lf 1008901980485607470) (lf 1153049061915164752) (lf 118208171532423)) (node (lf 516139) (lf 9297969755648862617644) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 140753998405750) (lf 1663131) (lf 1663131)) (node (lf 3490059) (lf 1153049057888632852) (lf 3490059) (lf 3490059)))) (node (node (node (lf 11074084997) (lf 3293509) (lf 7674674287159932289060) (lf 11074084997)) (node (lf 56628540203047) (lf 8264852992934283558928) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026937276495052932) (lf 1008906378532208694) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274535) (lf 1153035862943596552) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552835723) (lf 3473785) (lf 891813885987192880) (lf 112711552835723)) (node (lf 26941189349415) (lf 94562832187416) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535523139655) (lf 1071941932861472780) (lf 44535523139655) (lf 44535523139655)) (node (lf 7315529777) (lf 9076861010750892507148) (lf 7315529777) (lf 7315529777))) (node (node (lf 114358941237384) (lf 123151745310744) (lf 8560181070686570725444) (lf 114358941237384)) (node (lf 9002857885867424759956) (lf 9297933719155262193694) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443416725) (lf 129752774836272) (lf 16443416725) (lf 16443416725)) (node (lf 14020088513050138345532) (lf 1153003977911222292) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 3825410069) (lf 1008913531129298998) (lf 1153055660595642472) (lf 3825410069)) (node (lf 4362575917) (lf 8265060173910305767468) (lf 4362575917) (lf 4362575917)) (node (lf 14832804045) (lf 7231790284410349322248) (lf 14832804045) (lf 14832804045)) (node (lf 3391773) (lf 1153011674626949142) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764852231) (lf 3539277) (lf 9002902910864219226148) (lf 4764852231)) (node (lf 11208532105) (lf 8264925050528321617936) (lf 11208532105) (lf 11208532105)) (node (lf 57729796874311) (lf 9298113881832055013440) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 666609713886167052) (lf 1908841) (lf 1908841))) (node (node (lf 43433863536651) (lf 711647910458277904) (lf 1071965570347876400) (lf 43433863536651)) (node (lf 1071961176664260774) (lf 1135002771930857496) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1712209) (lf 698140415546802196) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 6789140487533087719438) (lf 2007157) (lf 2007157))) (node (node (lf 5704425491) (lf 954849988058832926) (lf 1153049061109858372) (lf 5704425491)) (node (lf 135802505339063) (lf 864777994706092062) (lf 135802505339063) (lf 135802505339063)) (node (lf 14967038151) (lf 1071964473856475204) (lf 14967038151) (lf 14967038151)) (node (lf 16577847487) (lf 891794094777827348) (lf 16577847487) (lf 16577847487))) (node (node (lf 122606218043535) (lf 13086867528) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592311) (lf 7896026214343152943150) (lf 4362592311) (lf 4362592311)) (node (lf 6510321745) (lf 1153003977105915912) (lf 6510321745) (lf 6510321745)) (node (lf 3326245) (lf 7674728322658879438870) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3244337) (lf 1153049058022850582) (lf 1106053)) (node (lf 6510092313) (lf 1008923970718318659) (lf 6510092313) (lf 6510092313)) (node (lf 141300197744825) (lf 9298113871936450363438) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990891) (lf 1044909887320358920) (lf 1990891) (lf 1990891))) (node (node (lf 9740205138888510980100) (lf 3473755) (lf 1107976775717486630) (lf 9740205138888510980100)) (node (lf 11611234443) (lf 79170072281104) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162573) (lf 698136016694919176) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639757) (lf 1062926485121531916) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1187857) (lf 1135014318145765392) (lf 140753461166128) (lf 1187857)) (node (lf 12282388627) (lf 1008911876090232856) (lf 12282388627) (lf 12282388627)) (node (lf 123159329734800) (lf 1071941933532561430) (lf 123159329734800) (lf 123159329734800)) (node (lf 7986896983) (lf 8560172033800502018062) (lf 7986896983) (lf 7986896983))) (node (node (lf 30238650327059) (lf 1008900885470511148) (lf 8781713137456840015942) (lf 30238650327059)) (node (lf 3825639449) (lf 9298167906335885885470) (lf 3825639449) (lf 3825639449)) (node (lf 1007699) (lf 1108013062084804712) (lf 1007699) (lf 1007699)) (node (lf 3449251) (lf 8707754996888236507156) (lf 3449251) (lf 3449251)))) (node (node (node (lf 872488965) (lf 3506491) (lf 1153012775078117412) (lf 872488965)) (node (lf 12148121765) (lf 963849490866044944) (lf 12148121765) (lf 12148121765)) (node (lf 1613893) (lf 1008905279020580916) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 1153029265873731592) (lf 16443580645) (lf 16443580645))) (node (node (lf 1155085) (lf 3408241) (lf 8781587019075087368230) (lf 1155085)) (node (lf 90673421238059478307602444) (lf 819741997224149016) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912724033677) (lf 698136016963354636) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503516619794991923246) (lf 9002902897670079692812) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 44533509398541) (lf 112155286855704) (lf 8781587028970692018232) (lf 44533509398541)) (node (lf 101716973740197) (lf 138546787237912) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308438262509879316) (lf 936839992360697894) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 206716105818216) (lf 8781713106670514438158) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 963857191810515078) (lf 98966985834548) (lf 1153051260938453072) (lf 963857191810515078)) (node (lf 1548467) (lf 9297978762848117375020) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 8707493781512778776584) (lf 6510321741) (lf 6510321741)) (node (lf 3244301) (lf 1153052356423565332) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221601413) (lf 3227975) (lf 7305793448880598712356) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 7084324422609508073488) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 56630687899719) (lf 105558351347776) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986798631) (lf 8781713103371979554824) (lf 7986798631) (lf 7986798631))) (node (node (lf 112711552835717) (lf 3375485) (lf 1107986671322202160) (lf 112711552835717)) (node (lf 25841409253391) (lf 963864884028997656) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028331806735) (lf 698140415144149006) (lf 61028331806735) (lf 61028331806735)) (node (lf 1657385143260282928) (lf 6051198666989325418510) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 3422724115) (lf 138551552344088) (lf 9076689904751377694788) (lf 3422724115)) (node (lf 1499191) (lf 8264925058224903012382) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 17181138992) (lf 1761367) (lf 1761367)) (node (lf 141304224719037) (lf 7305649324896429572116) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1302683) (lf 107215269249088) (lf 1153052362329145452) (lf 1302683)) (node (lf 499765) (lf 8265096202707324796972) (lf 499765) (lf 499765)) (node (lf 6510338135) (lf 8707529810309797806088) (lf 6510338135) (lf 6510338135)) (node (lf 3522845) (lf 7674593214670058078230) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9597689991) (lf 3457359) (lf 8707800041680603316260) (lf 9597689991)) (node (lf 15637733513) (lf 810727102998806544) (lf 15637733513) (lf 15637733513)) (node (lf 44535120437257) (lf 112155421147208) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 738667307924226060) (lf 1925227) (lf 1925227))) (node (node (lf 81604190059559036492267526) (lf 878296495001272336) (lf 1044949469739221040) (lf 81604190059559036492267526)) (node (lf 35737416622125) (lf 918833285130780696) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535523155985) (lf 882790749048438804) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852433461) (lf 8560027918612425900046) (lf 7852433461) (lf 7852433461))) (node (node (lf 3556941829) (lf 1008913529518686238) (lf 1153051260133146692) (lf 3556941829)) (node (lf 135801968320663) (lf 7896071241543333707806) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577650839) (lf 936857584546742342) (lf 16577650839) (lf 16577650839)) (node (lf 135255903944894) (lf 1098959680723877908) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 999903581552459918) (lf 138551552344136) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228243487) (lf 7527136368864564609070) (lf 4228243487) (lf 4228243487)) (node (lf 15101305041) (lf 7305649318299359805448) (lf 15101305041) (lf 15101305041)) (node (lf 3260711) (lf 9076680872263355498518) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597573) (lf 3522869) (lf 1153051257046138902) (lf 1597573)) (node (lf 319523) (lf 1135030259721961539) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 864790089333997620) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990819) (lf 7231952413996934955016) (lf 1990819) (lf 1990819))) (node (node (lf 9731907719) (lf 3375457) (lf 7674728331454972461094) (lf 9731907719)) (node (lf 8633859947400709554314) (lf 8265060158517142978576) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827885064449117683724) (lf 747682759421771784) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127590573) (lf 7231952416195958210572) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 44531361898509) (lf 94568939094040) (lf 8560172056890246201400) (lf 44531361898509)) (node (lf 31339638579237) (lf 116553870278680) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309199059) (lf 882795697320525860) (lf 16309199059) (lf 16309199059)) (node (lf 65428660084791) (lf 8560181040999756775438) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 84022336846697872777953286) (lf 1135014320024813612) (lf 1153052359779008582) (lf 84022336846697872777953286)) (node (lf 12416639157) (lf 7527055302971760164908) (lf 12416639157) (lf 12416639157)) (node (lf 1810643) (lf 1108015261108060268) (lf 1810643) (lf 1810643)) (node (lf 3383707) (lf 8707800032884510294036) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 936838887815643172) (lf 1409392645)) (node (lf 15369412773) (lf 6420178585559972954128) (lf 15369412773) (lf 15369412773)) (node (lf 97926681079912863791333380) (lf 864791188845625398) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 9002902895471056437256) (lf 15906676933) (lf 15906676933))) (node (node (lf 3020038157) (lf 3506545) (lf 8707908129171172032550) (lf 3020038157)) (node (lf 130304812884109) (lf 86866653331480) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886822541) (lf 747682759690207244) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976937) (lf 8707800028486463782924) (lf 7449976937) (lf 7449976937))) (node (node (lf 5436219409) (lf 13086867480) (lf 8707908139066776682552) (lf 5436219409)) (node (lf 103916265447573) (lf 1135024762163740696) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443416787) (lf 1098969578946330662) (lf 16443416787) (lf 16443416787)) (node (lf 1024123) (lf 1153052356020912142) (lf 1024123) (lf 1024123))) (node (node (lf 7896026205551422750854) (lf 954862087988478004) (lf 9076897076931306881104) (lf 7896026205551422750854)) (node (lf 1564843) (lf 8265006130714777223212) (lf 1564843) (lf 1564843)) (node (lf 8389369941) (lf 639585917098639368) (lf 8389369941) (lf 8389369941)) (node (lf 3293455) (lf 738672805482364950) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7231862348606289805445) (lf 3375433) (lf 8781532974780047196196) (lf 7231862348606289805445)) (node (lf 15503581351) (lf 7822194185559232315408) (lf 15503581351) (lf 15503581351)) (node (lf 126458200121538) (lf 918839882334961728) (lf 126458200121538) (lf 126458200121538)) (node (lf 15638257863) (lf 9003083039456151584776) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828891648401546) (lf 3473789) (lf 1044942872669356080) (lf 918828891648401546)) (node (lf 91277957943850287122169894) (lf 819750793317302296) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232104501263) (lf 828747553117241358) (lf 52232104501263) (lf 52232104501263)) (node (lf 7986913395) (lf 6051207674188580175886) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013707411) (lf 810737553727979550) (lf 8781587035567761784900) (lf 12013707411)) (node (lf 30239992635415) (lf 7822230222052832739358) (lf 30239992635415) (lf 30239992635415)) (node (lf 12617996332616565440534) (lf 1062950677531951160) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1153060609204256988) (lf 9002749779680795328532) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 761877) (lf 963877535526600768) (lf 1153056760912593012) (lf 761877)) (node (lf 1024061) (lf 9298167914032467279916) (lf 1024061) (lf 1024061)) (node (lf 6375989279) (lf 6124994647185017716744) (lf 6375989279) (lf 6375989279)) (node (lf 3490079) (lf 936831191234248726) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134610055) (lf 3391829) (lf 1153035864822644772) (lf 10134610055)) (node (lf 15637880969) (lf 9297969740255699828752) (lf 15637880969) (lf 15637880969)) (node (lf 12101532530700077023240) (lf 1135030259721961544) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15906726059) (lf 7674584201973245181964) (lf 15906726059) (lf 15906726059))) (node (node (lf 96216999387275) (lf 864780748316999696) (lf 1107999865461932080) (lf 96216999387275)) (node (lf 3288719377) (lf 1135006070465789976) (lf 3288719377) (lf 3288719377)) (node (lf 5436465169) (lf 1062934734143586324) (lf 5436465169) (lf 5436465169)) (node (lf 134706483601589) (lf 1153011674090078222) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117110136283269) (lf 783720904101576748) (lf 1153056757691367492) (lf 117110136283269)) (node (lf 9076626847213796245654) (lf 963857187447832606) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15034138836) (lf 1098987171132375110) (lf 15034138836) (lf 15034138836)) (node (lf 141304224555201) (lf 8560117993903508357140) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 532511) (lf 954875284275494988) (lf 532511) (lf 532511)) (node (lf 1581247) (lf 8265006131814288850990) (lf 1581247) (lf 1581247)) (node (lf 843877) (lf 9002749773083725561864) (lf 843877) (lf 843877)) (node (lf 3391789) (lf 8707754997987748134934) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597575) (lf 3473719) (lf 747687701318516772) (lf 1597575)) (node (lf 1466531) (lf 783705503086870544) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 8265006135112823734324) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 8707691939896383438856) (lf 7047258181) (lf 7047258181))) (node (node (lf 1006739467) (lf 3539297) (lf 1153029267886997542) (lf 1006739467)) (node (lf 33538393350181) (lf 1134986279256702992) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724082885) (lf 891797947497889800) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413930598572) (lf 7305793435686459179020) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3288473615) (lf 98966985670680) (lf 7674737348549831868472) (lf 3288473615)) (node (lf 31339638464533) (lf 112155421147160) (lf 31339638464533) (lf 31339638464533)) (node (lf 8929188018558074372242) (lf 1044925283906158628) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781975) (lf 8560226076996030562318) (lf 16577781975) (lf 16577781975))) (node (node (lf 100615985488019) (lf 918829986596020270) (lf 8707908152260916215888) (lf 100615985488019)) (node (lf 516157) (lf 9297942734051098345516) (lf 516157) (lf 516157)) (node (lf 1827019) (lf 1108016360619688046) (lf 1827019) (lf 1827019)) (node (lf 3260681) (lf 1153035863748902932) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 1107975676205858852) (lf 4630683653)) (node (lf 125906229436549) (lf 7526983229984559317008) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747289221) (lf 100060793208886) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 8707800026287440527368) (lf 15369543845) (lf 15369543845))) (node (node (lf 5167751181) (lf 3375481) (lf 9076861025044543668262) (lf 5167751181)) (node (lf 1062952877763674252) (lf 1134993975837704216) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707800064226900869260) (lf 891797947766325260) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449944113) (lf 8707908114877520871436) (lf 7449944113) (lf 7449944113))) (node (node (lf 114908697043081) (lf 117658683621400) (lf 1153051259327840312) (lf 114908697043081)) (node (lf 103915996881045) (lf 7527046288075924013086) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443482325) (lf 107762541953072) (lf 16443482325) (lf 16443482325)) (node (lf 68727329366109) (lf 7305586274501646270484) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1677910025) (lf 1135006073083625524) (lf 9003074085033454960744) (lf 1677910025)) (node (lf 1400987) (lf 1008900880974020652) (lf 1400987) (lf 1400987)) (node (lf 1024093) (lf 5534689829625983565832) (lf 1024093) (lf 1024093)) (node (lf 3162391) (lf 7674584207470803320854) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2617319431) (lf 3391821) (lf 7674737337554715590692) (lf 2617319431)) (node (lf 100617059360903) (lf 7084333429808762830864) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575395639430) (lf 963875879145553984) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 639588116121894924) (lf 16040911015) (lf 16040911015))) (node (node (lf 25840603766799) (lf 89619861536784) (lf 140750642249776) (lf 25840603766799)) (node (lf 91277957943849737030778894) (lf 95662746484760) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364581849158054887438) (lf 1044920335231418382) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16577880275) (lf 8707538820807587446798) (lf 16577880275) (lf 16577880275))) (node (node (lf 7748434236364146507923) (lf 918821190502735902) (lf 8707908145663846449220) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 819741998834958366) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038389123694614) (lf 891820488761327684) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1139544861982818492) (lf 8707610881700160389140) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1302559) (lf 1135012670153392192) (lf 1302559) (lf 1302559)) (node (lf 12685058221) (lf 7822230230848925761582) (lf 12685058221) (lf 12685058221)) (node (lf 1827031) (lf 7305586267904576503816) (lf 1827031) (lf 1827031)) (node (lf 3195173) (lf 7674674279463350894614) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355901063) (lf 3359063) (lf 8781713118765142343716) (lf 13355901063)) (node (lf 1044936279761125512) (lf 864770298124697616) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15772262603) (lf 1135023662652096590) (lf 15772262603) (lf 15772262603)) (node (lf 1071986469458493610) (lf 7674593209172499939340) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 96217938911371) (lf 79170072240144) (lf 1099005860212703280) (lf 96217938911371)) (node (lf 4362477585) (lf 100060793061400) (lf 4362477585) (lf 4362477585)) (node (lf 6510223433) (lf 140747421474836) (lf 6510223433) (lf 6510223433)) (node (lf 134705544077493) (lf 1153012773601722382) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 954862087049461892) (lf 864785697394393132) (lf 9002947965552190685254) (lf 954862087049461892)) (node (lf 35737953558581) (lf 7822338308443889827870) (lf 35737953558581) (lf 35737953558581)) (node (lf 778333) (lf 1062963871671484496) (lf 778333) (lf 778333)) (node (lf 3195139) (lf 7305793440084505690132) (lf 3195139) (lf 3195139))) (node (node (lf 6509813777) (lf 117653516173379) (lf 6509813777) (lf 6509813777)) (node (lf 12819226783) (lf 918829986730311726) (lf 12819226783) (lf 12819226783)) (node (lf 1925349) (lf 7674593206973476683784) (lf 1925349) (lf 1925349)) (node (lf 3359023) (lf 8707800033984021921814) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 90119) (lf 3522863) (lf 8707908120375079010326) (lf 90119)) (node (lf 794641) (lf 1008922877850550356) (lf 794641) (lf 794641)) (node (lf 4362575921) (lf 963865983540903982) (lf 4362575921) (lf 4362575921)) (node (lf 1990887) (lf 882780298319101960) (lf 1990887) (lf 1990887))) (node (node (lf 40133852274697) (lf 3359067) (lf 1153056755543883812) (lf 40133852274697)) (node (lf 3154468875) (lf 8265006115321614434320) (lf 3154468875) (lf 3154468875)) (node (lf 42336231399437) (lf 129752774959212) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389500973) (lf 891789696731316236) (lf 8389500973) (lf 8389500973))) (node (node (lf 783713206245908618) (lf 1008913528579162128) (lf 1108015258624950320) (lf 783713206245908618)) (node (lf 12282405043) (lf 105558351282200) (lf 12282405043) (lf 12282405043)) (node (lf 14027423888) (lf 936833944711200790) (lf 14027423888) (lf 14027423888)) (node (lf 9298262528114529304756) (lf 1153022669206519822) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 30238650343447) (lf 94568939372588) (lf 9003056051943247773766) (lf 30238650343447)) (node (lf 3825655833) (lf 8265096195010743402526) (lf 3825655833) (lf 3825655833)) (node (lf 778315) (lf 1062977065811017832) (lf 778315) (lf 778315)) (node (lf 3318163) (lf 1153029266679037972) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 3359035) (lf 8560036937906308562980) (lf 1597587)) (node (lf 10773348923200854310916) (lf 918813493921251344) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630403) (lf 7822338320538517733428) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 8707745983091911983112) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624270987) (lf 3285391) (lf 1153030367398641702) (lf 13624270987)) (node (lf 90673421238059478307651620) (lf 774706000279355416) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886871693) (lf 1098963530357309448) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 7674737324360576057356) (lf 1957999) (lf 1957999))) (node (node (lf 44531361882121) (lf 10939334680) (lf 1153030368606601272) (lf 44531361882121)) (node (lf 93091568025198314593337380) (lf 116553870327832) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135043605) (lf 828753601303609382) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913337) (lf 1153035863346249742) (lf 7986913337) (lf 7986913337))) (node (node (lf 118209782210711) (lf 1008913530592428078) (lf 8781713142954398154832) (lf 118209782210711)) (node (lf 417835) (lf 7084369473998944649260) (lf 417835) (lf 417835)) (node (lf 999920077649821850) (lf 5239505895649074839560) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3522827) (lf 9003074038853966594068) (lf 3522827) (lf 3522827)))) (node (node (node (lf 13221568645) (lf 3342661) (lf 8560118002699601379364) (lf 13221568645)) (node (lf 10846928735012479320070) (lf 6420241635954756255760) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1630279) (lf 8265105215404137693238) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 8707908112678497615880) (lf 7449927751) (lf 7449927751))) (node (node (lf 95117487743109) (lf 3506553) (lf 936849882931986480) (lf 95117487743109)) (node (lf 26941189316623) (lf 918828887084204056) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232238784583) (lf 1098963530625744908) (lf 52232238784583) (lf 52232238784583)) (node (lf 7047094321) (lf 1153051256375050252) (lf 7047094321) (lf 7047094321))) (node (node (lf 114358941221000) (lf 123158389325848) (lf 8707755023276515573828) (lf 114358941221000)) (node (lf 9002839869819446395028) (lf 7084333437505344225310) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510330671253) (lf 130852286480432) (lf 121510330671253) (lf 121510330671253)) (node (lf 114852565098911132447113276) (lf 6125057704176870785044) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 31337759285257) (lf 105557948653632) (lf 1153056760107286632) (lf 31337759285257)) (node (lf 532541) (lf 9298077842039919706156) (lf 532541) (lf 532541)) (node (lf 16980353237) (lf 7305577260705321746440) (lf 16980353237) (lf 16980353237)) (node (lf 3440925) (lf 747680004737122326) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617434119) (lf 3359055) (lf 9076689887159191650340) (lf 2617434119)) (node (lf 15637733541) (lf 7084360451406527102992) (lf 15637733541) (lf 15637733541)) (node (lf 44535120453641) (lf 8265105220901695832128) (lf 44535120453641) (lf 44535120453641)) (node (lf 860261) (lf 8707529812508821061644) (lf 860261) (lf 860261))) (node (node (lf 43432789794823) (lf 878288798419763216) (lf 1098987168514752560) (lf 43432789794823)) (node (lf 1071952929991475342) (lf 819754091852234776) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535523156041) (lf 738675560972320788) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727329415253) (lf 7231862345302922264590) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3556974613) (lf 954870333990141982) (lf 8781713136357328388164) (lf 3556974613)) (node (lf 101717107859607) (lf 7527136360068471586846) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967038103) (lf 1098986071620747332) (lf 14967038103) (lf 14967038103)) (node (lf 140753999085790) (lf 936830091722620948) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 855771350710796430) (lf 117653516124227) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592303) (lf 8264961095818015064110) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348688) (lf 6125057697579801018376) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162407) (lf 8560172038198548529174) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 8781713111068560949270) (lf 1138821)) (node (lf 6510092305) (lf 1008923977362178134) (lf 6510092305) (lf 6510092305)) (node (lf 141300197728441) (lf 9298167915131978907694) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925315) (lf 1071931485487235080) (lf 1925315) (lf 1925315))) (node (node (lf 9740205143286557491204) (lf 3490139) (lf 140748628820006) (lf 9740205143286557491204)) (node (lf 15772000427) (lf 1008885487811231760) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 698139315229851656) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 1098955282677366796) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9346855575561) (lf 89620801110040) (lf 140753863868464) (lf 9346855575561)) (node (lf 16308953267) (lf 1135012667535654936) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 140747891458070) (lf 1728595) (lf 1728595)) (node (lf 7986896951) (lf 8707745986390446866446) (lf 7986896951) (lf 7986896951))) (node (node (lf 47830836371475) (lf 1008900880973979692) (lf 9003074066341757288518) (lf 47830836371475)) (node (lf 4362543129) (lf 6641611587432091074604) (lf 4362543129) (lf 4362543129)) (node (lf 1007691) (lf 140753058881640) (lf 1007691) (lf 1007691)) (node (lf 3482023) (lf 9076689878363098628116) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409359877) (lf 3522875) (lf 828752495148138532) (lf 1409359877)) (node (lf 11611185285) (lf 1008885487810838544) (lf 11611185285) (lf 11611185285)) (node (lf 46734412161093) (lf 8265096207105371308084) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 7674737322161552801800) (lf 15638241477) (lf 15638241477))) (node (node (lf 1140957195) (lf 3441009) (lf 9002947947960004640806) (lf 1140957195)) (node (lf 130303739125925) (lf 864777994168942616) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323533) (lf 698139315498287116) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943791) (lf 9076689873965052117004) (lf 16040943791) (lf 16040943791))) (node (node (lf 3288473609) (lf 112163272884248) (lf 9002947957855609290808) (lf 3288473609)) (node (lf 101716973740181) (lf 1008922871206674456) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726246480931749908) (lf 1044926383417786406) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 206716105818168) (lf 9076861011850404134926) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 963870386419851410) (lf 918833290969448500) (lf 9003083079038570184784) (lf 963870386419851410)) (node (lf 1548459) (lf 864785691287486508) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 1152998479547695112) (lf 8389402717) (lf 8389402717)) (node (lf 3293453) (lf 1153055654958497812) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074183301) (lf 3260743) (lf 7674728330355460833316) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 774698305577123856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 963875879145504832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 9003074032256896827400) (lf 6912794663) (lf 6912794663))) (node (node (lf 774698310208405636) (lf 3391869) (lf 140749836845104) (lf 774698310208405636)) (node (lf 61026049810471) (lf 1008900880973791256) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197556295) (lf 738675560569667598) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657385142991847472) (lf 7231790287708884205582) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 5570207763) (lf 774708756708950046) (lf 1153030369411907652) (lf 5570207763)) (node (lf 31339772698647) (lf 7084360459103108497438) (lf 31339772698647) (lf 31339772698647)) (node (lf 47834326425623) (lf 882806692436803640) (lf 47834326425623) (lf 47834326425623)) (node (lf 141304224653533) (lf 7674584206371291693076) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1269907) (lf 954868685058244672) (lf 9076897092324469669996) (lf 1269907)) (node (lf 8389107765) (lf 9298113870836938735660) (lf 8389107765) (lf 8389107765)) (node (lf 6510338127) (lf 8781316786604770230280) (lf 6510338127) (lf 6510338127)) (node (lf 3408159) (lf 8707610882799672016918) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134560903) (lf 3490127) (lf 8781587017975575740452) (lf 10134560903)) (node (lf 12416491657) (lf 7822230214356251344912) (lf 12416491657) (lf 12416491657)) (node (lf 57729259970569) (lf 117653516173384) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 6789140486433576091660) (lf 7449976939) (lf 7449976939))) (node (node (lf 81605370723237347941498886) (lf 783715955024183312) (lf 1062963868517138480) (lf 81605370723237347941498886)) (node (lf 26941189365777) (lf 98961281417240) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750412361) (lf 891797948303196180) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727329169461) (lf 8781388847497343172622) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5704687637) (lf 1134996726899245086) (lf 9003083072441500418116) (lf 5704687637)) (node (lf 7010591510958326464662) (lf 8265006123018195828766) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 1044943975603830854) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249050849) (lf 1107966880112836628) (lf 17249050849) (lf 17249050849))) (node (node (lf 8191210140077751713934) (lf 112161125417036) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575607) (lf 864786791201767470) (lf 12953575607) (lf 12953575607)) (node (lf 17248821469) (lf 7674584199774221926408) (lf 17248821469) (lf 17248821469)) (node (lf 3309863) (lf 1153029266813255702) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 1153052356557783062) (lf 1138823)) (node (lf 1351843) (lf 1135030264486920288) (lf 1351843) (lf 1351843)) (node (lf 140750441922748) (lf 7527136372163099492404) (lf 140750441922748) (lf 140750441922748)) (node (lf 8929278100447367282850) (lf 7305739390291907379208) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9731907717) (lf 3408225) (lf 8560172046994641551398) (lf 9731907717)) (node (lf 1417261) (lf 9298077826646756917264) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 85221278351368) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307497500845) (lf 7674674273965792755724) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1140973577) (lf 107213926793240) (lf 8707746009480191049784) (lf 1140973577)) (node (lf 64325255864371) (lf 117653516124184) (lf 64325255864371) (lf 64325255864371)) (node (lf 14295916691) (lf 891802896575283236) (lf 14295916691) (lf 14295916691)) (node (lf 13798700558169410289718) (lf 8707754993589701623822) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 84023517438318590189256710) (lf 864786796906020910) (lf 9076897071433748742214) (lf 84023517438318590189256710)) (node (lf 12953526455) (lf 783720898397323308) (lf 12953526455) (lf 12953526455)) (node (lf 1810635) (lf 1108015258960576620) (lf 1810635) (lf 1810635)) (node (lf 3178761) (lf 8781587009179482718228) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 1044925280483147812) (lf 2483134469)) (node (lf 99517413499013) (lf 6715326490739862650896) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 864791189248278582) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 9076689871766028861448) (lf 15906676901) (lf 15906676901))) (node (node (lf 5167521805) (lf 3539313) (lf 1153049059096592422) (lf 5167521805)) (node (lf 846771849111306380) (lf 954849988058529816) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306960629901) (lf 85221546786828) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449976913) (lf 8781587004781436207116) (lf 7449976913) (lf 7449976913))) (node (node (lf 79724190736521) (lf 116559171977240) (lf 1153049060304551992) (lf 79724190736521)) (node (lf 101716973625493) (lf 1135030259721961496) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916693) (lf 1107976778201088038) (lf 14295916693) (lf 14295916693)) (node (lf 1007731) (lf 6051207677487115059220) (lf 1007731) (lf 1007731))) (node (node (lf 1677910037) (lf 1008905283517022260) (lf 1153055658985029712) (lf 1677910037)) (node (lf 1564827) (lf 9298023798844391161900) (lf 1564827) (lf 1564827)) (node (lf 761941) (lf 7674485120582419595272) (lf 761941) (lf 761941)) (node (lf 3424531) (lf 6789140491931134230550) (lf 3424531) (lf 3424531)))) (node (node (node (lf 1105927) (lf 3424585) (lf 9002893903664964468772) (lf 1105927)) (node (lf 12282290311) (lf 7895981161854204739600) (lf 12282290311) (lf 12282290311)) (node (lf 117661100425350) (lf 8265060184905422045248) (lf 117661100425350) (lf 117661100425350)) (node (lf 15638257831) (lf 1153052355618258952) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828891447050372) (lf 3506557) (lf 1062957271447273520) (lf 918828891447050372)) (node (lf 91277957880799342247591950) (lf 864786790262095896) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 61028197523471) (lf 882790748645785614) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577896691) (lf 6124994650483552600078) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 864780749256523806) (lf 9002947964452679057476) (lf 14161191059)) (node (lf 34638307581975) (lf 8264952079822667284510) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104422856248672278) (lf 1071957876786708536) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153060609204256956) (lf 1153011674492731412) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 499725) (lf 1008911880586788928) (lf 499725) (lf 499725)) (node (lf 12953559221) (lf 7084360467899201519662) (lf 12953559221) (lf 12953559221)) (node (lf 15101321431) (lf 675614714117668872) (lf 15101321431) (lf 15101321431)) (node (lf 3178785) (lf 1044917583901753366) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11208351879) (lf 3424597) (lf 8707908128071660404772) (lf 11208351879)) (node (lf 101166211170440) (lf 7084369458605781860368) (lf 101166211170440) (lf 101166211170440)) (node (lf 1663051) (lf 1008918473160114252) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 8707601870102859120652) (lf 16040943819) (lf 16040943819))) (node (node (lf 87420906365063) (lf 878307490117713936) (lf 140751447654448) (lf 87420906365063)) (node (lf 35737416605713) (lf 864791188308672536) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436448841) (lf 1071941933398343700) (lf 5436448841) (lf 5436448841)) (node (lf 139104664461525) (lf 7231871352502177021966) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 98966046916740) (lf 878297596391964716) (lf 8560226107782356140102) (lf 98966046916740)) (node (lf 9076653869361651826838) (lf 1008893184392626206) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1753300) (lf 1107994370387132486) (lf 1753300) (lf 1753300)) (node (lf 141304157438144) (lf 8707691946493453205524) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 794655) (lf 1008918473160097859) (lf 794655) (lf 794655)) (node (lf 12819292335) (lf 9298023799943902789678) (lf 12819292335) (lf 12819292335)) (node (lf 843843) (lf 1153011673687425032) (lf 843843) (lf 843843)) (node (lf 3457325) (lf 9076689879462610255894) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204363) (lf 3506487) (lf 6789149506826970382372) (lf 1204363)) (node (lf 1351717) (lf 810727101253746704) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 9298023803242437673012) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 1153022668803866632) (lf 7047258149) (lf 7047258149))) (node (node (lf 9814001136676590682123) (lf 3162467) (lf 7674737338654227218470) (lf 9814001136676590682123)) (node (lf 26941055082509) (lf 9298113855443775946768) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323595) (lf 936833943771676680) (lf 130306155323595) (lf 130306155323595)) (node (lf 1067481769849749676) (lf 7674728317161321299980) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5435957263) (lf 100066497314840) (lf 8560181064089500958776) (lf 5435957263)) (node (lf 64325255864357) (lf 954875276826345496) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 1062939682415673380) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 8707800029585975410702) (lf 16577781943) (lf 16577781943))) (node (node (lf 118208171532435) (lf 918841538044854318) (lf 8781695128555888640080) (lf 118208171532435)) (node (lf 499763) (lf 7527082324569524437036) (lf 499763) (lf 499763)) (node (lf 1826971) (lf 140753461534830) (lf 1826971) (lf 1826971)) (node (lf 3293449) (lf 8707908119275567382548) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 140748494602276) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 711647911196475408) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276964839618) (lf 1008906378532159542) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1892455) (lf 8781587002582412951560) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017446539126980612) (lf 3408249) (lf 1153051258119880742) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 783720896249823256) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132620) (lf 936833944040112140) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449747505) (lf 1153049057351761932) (lf 7449747505) (lf 7449747505))) (node (node (lf 79724123619464) (lf 117653516083224) (lf 1153052358839484472) (lf 79724123619464)) (node (lf 134702322458773) (lf 774706002561171486) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832803989) (lf 108862053597232) (lf 14832803989) (lf 14832803989)) (node (lf 14020088513050675347548) (lf 7674521155976508391444) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3825410071) (lf 864791194952532022) (lf 9076861061328427384936) (lf 3825410071)) (node (lf 855787295240175770) (lf 918828887218683948) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101305045) (lf 6051198663690790535176) (lf 15101305045) (lf 15101305045)) (node (lf 3277079) (lf 8560027923010472411158) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4764803079) (lf 3440973) (lf 8560181053094384680996) (lf 4764803079)) (node (lf 127005875364007) (lf 783705504831881232) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453701) (lf 1008911876090347584) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 7674485122781442850828) (lf 16577781959) (lf 16577781959))) (node (node (lf 43433863553039) (lf 79169333690384) (lf 936857579513495600) (lf 43433863553039)) (node (lf 131403384971407) (lf 954858784151683096) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644900102929465358) (lf 1062934733740933134) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880243) (lf 8781325797102559870990) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 918821190502998046) (lf 8781695121958818873412) (lf 1220629)) (node (lf 101717107957911) (lf 7822239229252087496734) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134471) (lf 936856485035114564) (lf 14430134471) (lf 14430134471)) (node (lf 17249001711) (lf 1153012774004375572) (lf 17249001711) (lf 17249001711))) (node (node (lf 2080563215) (lf 112155286896675) (lf 2080563215) (lf 2080563215)) (node (lf 16980091061) (lf 8264952088618760306734) (lf 16980091061) (lf 16980091061)) (node (lf 14967038111) (lf 7674521149379438624776) (lf 14967038111) (lf 14967038111)) (node (lf 3227941) (lf 8560117995003019984918) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13356032135) (lf 3408215) (lf 9076861023945032040484) (lf 13356032135)) (node (lf 127555698213000) (lf 7527136352371890192400) (lf 127555698213000) (lf 127555698213000)) (node (lf 13758980235) (lf 1135030259721961550) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 9002758782482003574796) (lf 1941613) (lf 1941613))) (node (node (lf 96217938911367) (lf 107212048023568) (lf 1108013059601662000) (lf 96217938911367)) (node (lf 11215908654132681342992) (lf 1008906378532012056) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436416017) (lf 738675561106538518) (lf 5436416017) (lf 5436416017)) (node (lf 1135041812513980628) (lf 891790796242944014) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 954862087049461892) (lf 878307491996762156) (lf 9076734941847163109446) (lf 954862087049461892)) (node (lf 31339772813337) (lf 9298077834343338311710) (lf 31339772813337) (lf 31339772813337)) (node (lf 761939) (lf 1071971070926241872) (lf 761939) (lf 761939)) (node (lf 3219847) (lf 7674728321559367811092) (lf 3219847) (lf 3219847))) (node (node (lf 204817) (lf 123151745400899) (lf 204817) (lf 204817)) (node (lf 1564847) (lf 7822338317239982850094) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 8707610875103090622472) (lf 1990885) (lf 1990885)) (node (lf 3408175) (lf 8781587010278994346006) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 155659) (lf 3178801) (lf 9003056025554968707094) (lf 155659)) (node (lf 794689) (lf 1135023665269669972) (lf 794689) (lf 794689)) (node (lf 4362543153) (lf 1008901980485697582) (lf 4362543153) (lf 4362543153)) (node (lf 1892547) (lf 891787497708060680) (lf 1892547) (lf 1892547))) (node (node (lf 9739988966106397196292) (lf 3391835) (lf 828753594659766310) (lf 9739988966106397196292)) (node (lf 7181033515) (lf 9298023783451228373008) (lf 7181033515) (lf 7181033515)) (node (lf 59928820162629) (lf 130852286586990) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315497005) (lf 936825693676109836) (lf 7315497005) (lf 7315497005))) (node (node (lf 783713206245908614) (lf 1134996725959720976) (lf 140753326932016) (lf 783713206245908614)) (node (lf 12148170899) (lf 954868679756480536) (lf 12148170899) (lf 12148170899)) (node (lf 123159329734800) (lf 1044920335768289302) (lf 123159329734800) (lf 123159329734800)) (node (lf 1135041811574325428) (lf 7305793436785970806798) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 47830836387863) (lf 107213927071788) (lf 9076843028238220197958) (lf 47830836387863)) (node (lf 35737953542169) (lf 9298113863140357341214) (lf 35737953542169) (lf 35737953542169)) (node (lf 1007711) (lf 1071984265065775208) (lf 1007711) (lf 1007711)) (node (lf 3350935) (lf 7674737328758622568468) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 8707610890496253411364) (lf 7158066364012550996100)) (node (lf 10773348927598900822020) (lf 79170071887888) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663171) (lf 8265060178308352278580) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 8781532959386884407304) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624500363) (lf 3309935) (lf 8560226090190170095654) (lf 13624500363)) (node (lf 90673421184014633310388236) (lf 783713199668314136) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 121510062301381) (lf 1107970729612066824) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449731119) (lf 8560181039900245147660) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288473613) (lf 4832387096) (lf 8560226100085774745656) (lf 3288473613)) (node (lf 93091568025198314593337364) (lf 117653516173336) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308438262509879364) (lf 882796796832153638) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7986815033) (lf 8707908115977032499214) (lf 7986815033) (lf 7986815033))) (node (node (lf 118209782145159) (lf 819754099167117364) (lf 9003074071839315427408) (lf 118209782145159)) (node (lf 11585104751533025017898) (lf 7527091331768779194412) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1810525) (lf 630578717843881992) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 9076861015148939018260) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000375941) (lf 3162439) (lf 8707691955289546227748) (lf 10000375941)) (node (lf 10847144912193109418018) (lf 6641602564839673528336) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 47834058006599) (lf 9298167919530025418806) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927719) (lf 9076842994153359736840) (lf 7449927719) (lf 7449927719))) (node (node (lf 112709673787525) (lf 3187075) (lf 1062950674377408560) (lf 112709673787525)) (node (lf 61026184060967) (lf 94563234840600) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028331806791) (lf 1107970729880502284) (lf 61028331806791) (lf 61028331806791)) (node (lf 1657385143260479568) (lf 1153052355886694412) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1204243) (lf 138549404860440) (lf 8781541999571487998020) (lf 1204243)) (node (lf 9002857884217955877012) (lf 783713201815928862) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 134150821412912) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304224719085) (lf 738671705970737172) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3825410057) (lf 107215269199936) (lf 9003083094431732973676) (lf 3825410057)) (node (lf 8389140541) (lf 1008900880974069804) (lf 8389140541) (lf 8389140541)) (node (lf 16980353229) (lf 7674512142180183867400) (lf 16980353229) (lf 16980353229)) (node (lf 3473693) (lf 7231871356900223533078) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764917767) (lf 3408207) (lf 1153030367264423972) (lf 4764917767)) (node (lf 12416508041) (lf 810727102596153360) (lf 12416508041) (lf 12416508041)) (node (lf 57729259986953) (lf 9298122889031309770816) (lf 57729259986953) (lf 57729259986953)) (node (lf 860233) (lf 9002677717688710758412) (lf 860233) (lf 860233))) (node (node (lf 43433863536647) (lf 774708755769425936) (lf 1107994367903711280) (lf 43433863536647)) (node (lf 1071961176664260750) (lf 864790088797028376) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750412365) (lf 747682760227078164) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389566549) (lf 7305649321597894688782) (lf 8389566549) (lf 8389566549))) (node (node (lf 5704458261) (lf 963857187447791646) (lf 9003074065242245660740) (lf 5704458261)) (node (lf 135802102669463) (lf 864777995108745246) (lf 135802102669463) (lf 135802102669463)) (node (lf 16577650887) (lf 1107993270875504708) (lf 16577650887) (lf 16577650887)) (node (lf 140753998954686) (lf 1044916484390125588) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 999886538786652302) (lf 123151745351715) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228309039) (lf 9297978763947629002798) (lf 4228309039) (lf 4228309039)) (node (lf 15101321425) (lf 738665108900970504) (lf 15101321425) (lf 15101321425)) (node (lf 3211559) (lf 8707745990788493377558) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 9003074039953478221846) (lf 1204357)) (node (lf 10625756967207314849808) (lf 1135024762163740739) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 106115624304824) (lf 7084369478396991160372) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925283) (lf 1098953083654111240) (lf 1925283) (lf 1925283))) (node (node (lf 9740205143287027277830) (lf 3539291) (lf 7674674288259443916838) (lf 9740205143287027277830)) (node (lf 11745452171) (lf 1134986279256653840) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947140) (lf 698140414741495816) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307900154029) (lf 1107962482066325516) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1140973581) (lf 86865915133976) (lf 7305793459875714990136) (lf 1140973581)) (node (lf 8929043885775664726162) (lf 112155286896664) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 747687708499165220) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 8781532962685419290638) (lf 7986798679) (lf 7986798679))) (node (node (lf 47832446984211) (lf 1008913530458210348) (lf 9076861042636729712710) (lf 47832446984211)) (node (lf 11511056563710617616408) (lf 6715398563727063498796) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 12765696389844770111562) (lf 1071986464089030764) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 3514795) (lf 1153030366190682132) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 882795691481890852) (lf 2483101701)) (node (lf 15369347237) (lf 1134986279256260624) (lf 15369347237) (lf 15369347237)) (node (lf 97926681115943860034904130) (lf 9298113875234985246772) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241445) (lf 8560181037701221892104) (lf 15638241445) (lf 15638241445))) (node (node (lf 3020005387) (lf 3457393) (lf 9076734924254977064998) (lf 3020005387)) (node (lf 130304812884133) (lf 86866250678296) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629957) (lf 698140415009931276) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911023) (lf 1153030365653811212) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957257) (lf 10939383832) (lf 9076734934150581715000) (lf 5435957257)) (node (lf 99517816152213) (lf 1135023662652096536) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308438262509764628) (lf 1062940781927301158) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 206716105719864) (lf 1153051256509267982) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 963870385950048390) (lf 918841538447507508) (lf 9076870055333542608976) (lf 963870385950048390)) (node (lf 1548443) (lf 7527136367765052981292) (lf 1548443) (lf 1548443)) (node (lf 794717) (lf 6051171642093026263048) (lf 794717) (lf 794717)) (node (lf 3162383) (lf 1153056754470141972) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221666949) (lf 3293511) (lf 8560172045895129923620) (lf 13221666949)) (node (lf 12282355879) (lf 7527046280379342618640) (lf 12282355879) (lf 12282355879)) (node (lf 98531217821732469624815622) (lf 1008911876090298432) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 9076861008551869251592) (lf 16040927463) (lf 16040927463))) (node (node (lf 918813498284261508) (lf 3416479) (lf 891820483057057840) (lf 918813498284261508)) (node (lf 34637770711055) (lf 1135001672419213336) (lf 34637770711055) (lf 34637770711055)) (node (lf 43435743043599) (lf 747682759824424974) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657384043480219696) (lf 7674512145478718750734) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 10109185075051545919507) (lf 878296495940796446) (lf 8560226106682844512324) (lf 10109185075051545919507)) (node (lf 65424767508519) (lf 810734799177547806) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 891813891691561016) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304224653501) (lf 8560027921910960783380) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1269899) (lf 954870336271843392) (lf 1153055660864077932) (lf 1269899)) (node (lf 499757) (lf 8265105209906579554348) (lf 499757) (lf 499757)) (node (lf 6376054863) (lf 1153002877594271752) (lf 6376054863) (lf 6376054863)) (node (lf 3440927) (lf 828744798566744086) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208302727) (lf 3539279) (lf 9002947946860493013028) (lf 11208302727)) (node (lf 15637880997) (lf 7896017190651223769104) (lf 15637880997) (lf 15637880997)) (node (lf 57729796874249) (lf 123151745400904) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 7231862344203410636812) (lf 16040960235) (lf 16040960235))) (node (node (lf 81605370723245044590043142) (lf 878297594512916496) (lf 1071971067906097200) (lf 81605370723245044590043142)) (node (lf 3288719405) (lf 954862082686615576) (lf 3288719405) (lf 3288719405)) (node (lf 5436465225) (lf 936833944576983060) (lf 5436465225) (lf 5436465225)) (node (lf 139104664576213) (lf 9002749776382260445198) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 83418980840614172431630340) (lf 1134993975838007326) (lf 1153052359644790852) (lf 83418980840614172431630340)) (node (lf 9076653869361651925158) (lf 9298023791147809767454) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 1062958374113345606) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249050817) (lf 140747420860436) (lf 17249050817) (lf 17249050817))) (node (node (lf 253977) (lf 112155421147203) (lf 253977) (lf 253977)) (node (lf 12953575599) (lf 7822284274044454305838) (lf 12953575599) (lf 12953575599)) (node (lf 17248821457) (lf 8707601867903835865096) (lf 17248821457) (lf 17248821457)) (node (lf 3326247) (lf 7674737329858134196246) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 1153055655092715542) (lf 1204359)) (node (lf 1368227) (lf 711647907975200784) (lf 1368227) (lf 1368227)) (node (lf 140750441922744) (lf 864790089736650804) (lf 140750441922744) (lf 140750441922744)) (node (lf 1876069) (lf 7674674271766769500168) (lf 1876069) (lf 1876069))) (node (node (lf 79174032212100) (lf 3490145) (lf 8707745999584586399782) (lf 79174032212100)) (node (lf 26941055131685) (lf 954842291477528592) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939107644646129676) (lf 828747552714588168) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127393965) (lf 8560117989505461846028) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 26939175854089) (lf 95660598911000) (lf 8781532985775163473976) (lf 26939175854089)) (node (lf 29140480991253) (lf 123151745351704) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309215443) (lf 936838892849070116) (lf 16309215443) (lf 16309215443)) (node (lf 16577880279) (lf 9076689875064563744782) (lf 16577880279) (lf 16577880279))) (node (node (lf 84023517546404981246148614) (lf 95668450951214) (lf 1153055658313941062) (lf 84023517546404981246148614)) (node (lf 12953526453) (lf 7822203208151649861676) (lf 12953526453) (lf 12953526453)) (node (lf 1810587) (lf 140753327317100) (lf 1810587) (lf 1810587)) (node (lf 3211529) (lf 9002947938064399990804) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3473729) (lf 1062939679261065252) (lf 4630618117)) (node (lf 125906229502117) (lf 7084261372214724771856) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 8265006136212335362102) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 1153030365385375752) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217707533) (lf 3252619) (lf 8781713119864653971494) (lf 42334217707533)) (node (lf 1062952877763674276) (lf 963857187447488536) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854109071898132676) (lf 828747552983023628) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976881) (lf 9076734909961325903884) (lf 7449976881) (lf 7449976881))) (node (node (lf 114908697059469) (lf 116553870237720) (lf 8781713129760258621496) (lf 114908697059469)) (node (lf 134702591025317) (lf 6641602572536254922782) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319301) (lf 140748629696550) (lf 134704470319301) (lf 134704470319301)) (node (lf 1007723) (lf 6789077440436839301140) (lf 1007723) (lf 1007723))) (node (node (lf 13745439023113) (lf 1008905279020490804) (lf 1153056758496673872) (lf 13745439023113)) (node (lf 1466539) (lf 918828887084433452) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 8707502788712033533960) (lf 8389369933) (lf 8389369933)) (node (lf 3195157) (lf 7231862349700968775702) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1006706695) (lf 3457353) (lf 9076680879959936892964) (lf 1006706695)) (node (lf 15503646887) (lf 8264916043329066860560) (lf 15503646887) (lf 15503646887)) (node (lf 126457193447558) (lf 9298077853035035983936) (lf 126457193447558) (lf 126457193447558)) (node (lf 16577847527) (lf 1153055654153191432) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828891648401540) (lf 3539325) (lf 1071964470836232240) (lf 918828891648401540)) (node (lf 91277957943850287122169870) (lf 95662343831576) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929465414) (lf 891797947900542990) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443662547) (lf 7231799294908138962958) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013723795) (lf 864777994370547742) (lf 9076734940747651481668) (lf 12013723795)) (node (lf 65424633159703) (lf 9297969747952281223198) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104419007622332438) (lf 1107986673805738040) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1153060609204125884) (lf 747678905225494548) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 761869) (lf 1008911876090257472) (lf 761869) (lf 761869)) (node (lf 12953559213) (lf 7527082325669036064814) (lf 12953559213) (lf 12953559213)) (node (lf 1843423) (lf 6789077433839769534472) (lf 1843423) (lf 1843423)) (node (lf 3244321) (lf 1107967979624464406) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13355835527) (lf 3473749) (lf 9003056033251550101540) (lf 13355835527)) (node (lf 127555698213028) (lf 819734301850910736) (lf 127555698213028) (lf 127555698213028)) (node (lf 5302231115) (lf 1135019264605536332) (lf 5302231115) (lf 5302231115)) (node (lf 16040943787) (lf 9002749775282748817420) (lf 16040943787) (lf 16040943787))) (node (node (lf 96216999387271) (lf 918813493921603600) (lf 1062977062656868400) (lf 96216999387271)) (node (lf 4362477613) (lf 100060390408216) (lf 4362477613) (lf 4362477613)) (node (lf 6510223437) (lf 1098963531162615828) (lf 6510223437) (lf 6510223437)) (node (lf 139104664461493) (lf 7674593210272011567118) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 116558232961156) (lf 810742501865848876) (lf 8707800060372300988486) (lf 116558232961156)) (node (lf 9076653868811560468630) (lf 1134993975838048286) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1835222) (lf 140750777180230) (lf 1835222) (lf 1835222)) (node (lf 3162371) (lf 8781478922788425629716) (lf 3162371) (lf 3162371))) (node (node (lf 4362330137) (lf 1008918479804039244) (lf 4362330137) (lf 4362330137)) (node (lf 12819292319) (lf 95662746697774) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 747672308155727880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506477) (lf 1153030366324899862) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1335435) (lf 3522871) (lf 7231871364596804927524) (lf 1335435)) (node (lf 29140078338053) (lf 819734300642705424) (lf 29140078338053) (lf 29140078338053)) (node (lf 614467) (lf 918833285130944564) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 7305793433487435923464) (lf 7315693637) (lf 7315693637))) (node (node (lf 9597722763) (lf 3195235) (lf 8707755006783841157158) (lf 9597722763)) (node (lf 59926672416805) (lf 8265105194513416765456) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724082829) (lf 1044920334828765192) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135037413930401964) (lf 8560172032700990390284) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 44533509398543) (lf 105564055535640) (lf 8707755016679445807160) (lf 44533509398543)) (node (lf 64325255864341) (lf 963882476215304216) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135158341) (lf 1071946881670430756) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577650871) (lf 8781587005880947834894) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782145171) (lf 95668451000366) (lf 9003056057440805912656) (lf 118209782145171)) (node (lf 499755) (lf 7822230229749414133804) (lf 499755) (lf 499755)) (node (lf 1728715) (lf 1108019659154571380) (lf 1728715) (lf 1728715)) (node (lf 3326217) (lf 9003056024455457079316) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 7231952429390097743908) (lf 9463472261)) (node (lf 1368103) (lf 7822131135164449013776) (lf 1368103) (lf 1368103)) (node (lf 954875284410613892) (lf 8265060179407863906358) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7449944167) (lf 9002947931467330224136) (lf 7449944167) (lf 7449944167))) (node (node (lf 95117487743115) (lf 3424633) (lf 1153052357631524902) (lf 95117487743115)) (node (lf 1062952877763625100) (lf 810742494416699416) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854107422429315212) (lf 1044920335097200652) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315726417) (lf 8781713105571002810380) (lf 7315726417) (lf 7315726417))) (node (node (lf 936828446616682632) (lf 117660831105048) (lf 1153055657374416952) (lf 936828446616682632)) (node (lf 6936804533563976614036) (lf 7822194193255813709854) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443416773) (lf 114359611818032) (lf 16443416773) (lf 16443416773)) (node (lf 14020088513050675347516) (lf 8559964871516177481748) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 31337759301641) (lf 1008906383028650038) (lf 1153051262549065832) (lf 31337759301641)) (node (lf 1548349) (lf 7822338316140471222316) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 6124985639985762959368) (lf 15101305037) (lf 15101305037)) (node (lf 3424537) (lf 8707601875600417259542) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1543626759) (lf 3457357) (lf 8707755005684329529380) (lf 1543626759)) (node (lf 8486322024707295297670) (lf 7527055287578597376016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 1135012667535769664) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 9002650696090946486284) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603750411) (lf 107212047581200) (lf 1044943972181000240) (lf 25840603750411)) (node (lf 131403384938639) (lf 963865983540641816) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929432590) (lf 1071941932995690510) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16309182643) (lf 6125057700878335901710) (lf 16309182643) (lf 16309182643))) (node (node (lf 1677893651) (lf 918841536971112478) (lf 9003056050843736145988) (lf 1677893651)) (node (lf 135802102669491) (lf 8264961087021922041886) (lf 135802102669491) (lf 135802102669491)) (node (lf 16577650899) (lf 1044942876092203076) (lf 16577650899) (lf 16577650899)) (node (lf 17248936159) (lf 828743699055116308) (lf 17248936159) (lf 17248936159))) (node (node (lf 10551960982613777367054) (lf 112163272884296) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 16980091053) (lf 7084369475098456277038) (lf 16980091053) (lf 16980091053)) (node (lf 1826975) (lf 8559964864919107715080) (lf 1826975) (lf 1826975)) (node (lf 3260709) (lf 1153022669743390742) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7305658333200028598407) (lf 3424599) (lf 1153051257985663012) (lf 7305658333200028598407)) (node (lf 127555698196616) (lf 864770298527350800) (lf 127555698196616) (lf 127555698196616)) (node (lf 15772246155) (lf 9298167936022699835476) (lf 15772246155) (lf 15772246155)) (node (lf 7315742797) (lf 1153012773467504652) (lf 7315742797) (lf 7315742797))) (node (node (lf 6420178585566483398790) (lf 954870333050617872) (lf 140753058463792) (lf 6420178585566483398790)) (node (lf 1466419) (lf 1135007169977434136) (lf 1466419) (lf 1466419)) (node (lf 6510223377) (lf 85222217875478) (lf 6510223377) (lf 6510223377)) (node (lf 1135041812513980596) (lf 936826793187737614) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 116560313360516) (lf 107213927022636) (lf 1153035867104346182) (lf 116560313360516)) (node (lf 3825655861) (lf 954849988058923038) (lf 3825655861) (lf 3825655861)) (node (lf 761931) (lf 1098992668690514000) (lf 761931) (lf 761931)) (node (lf 3227907) (lf 8560172037099036901396) (lf 3227907) (lf 3227907))) (node (node (lf 532505) (lf 123158389325902) (lf 532505) (lf 532505)) (node (lf 1564831) (lf 7896125293534955274286) (lf 1564831) (lf 1564831)) (node (lf 1876163) (lf 9002758780282980319240) (lf 1876163) (lf 1876163)) (node (lf 3440943) (lf 9002947939163911618582) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 9076843001849941131286) (lf 77978150488493595035746308)) (node (lf 6509764625) (lf 1135023667417153620) (lf 6509764625) (lf 6509764625)) (node (lf 11806208975238779568176) (lf 1135002771931119662) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892515) (lf 936823494652854280) (lf 1892515) (lf 1892515))) (node (node (lf 79791760533807327459983364) (lf 3440987) (lf 936839987327270950) (lf 79791760533807327459983364)) (node (lf 11745468587) (lf 918813493921644560) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 698134917183275016) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 1044912086343614476) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 783713206178758790) (lf 1134986279256612880) (lf 1108016358136594480) (lf 783713206178758790)) (node (lf 16308936883) (lf 963875879145439256) (lf 16308936883) (lf 16308936883)) (node (lf 15034097808) (lf 1062934734277804054) (lf 15034097808) (lf 15034097808)) (node (lf 2023543) (lf 7674728318260832927758) (lf 2023543) (lf 2023543))) (node (node (lf 47832447000599) (lf 954870334929666092) (lf 1153049061244076102) (lf 47832447000599)) (node (lf 4362543157) (lf 8265105202209998159902) (lf 4362543157) (lf 4362543157)) (node (lf 680011) (lf 1099005862830047336) (lf 680011) (lf 680011)) (node (lf 3416479) (lf 8560181044298291658772) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1089541) (lf 3473723) (lf 9002758795676143108132) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 954842291477086224) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 9298077846437966217268) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 9002893888271801679880) (lf 15906709733) (lf 15906709733))) (node (node (lf 7453250302387237781643) (lf 3375473) (lf 8707800042780114944038) (lf 7453250302387237781643)) (node (lf 90673421238059478307651596) (lf 810734797835190296) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323589) (lf 140747891343368) (lf 130306155323589) (lf 130306155323589)) (node (lf 61030076637231) (lf 8707754992490189996044) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 5435957261) (lf 13086818328) (lf 8707800052675719594040) (lf 5435957261)) (node (lf 93091568025198314593222676) (lf 123151745400856) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544200348022960848916) (lf 891803996086911014) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7852597305) (lf 1153049057485979662) (lf 7852597305) (lf 7852597305))) (node (node (lf 819742003734659206) (lf 864790095440904244) (lf 9076861048134287851600) (lf 819742003734659206)) (node (lf 1564861) (lf 8264961094718503436332) (lf 1564861) (lf 1564861)) (node (lf 6510321749) (lf 7674476113383164837896) (lf 6510321749) (lf 6510321749)) (node (lf 3195149) (lf 1153051256911921172) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074117765) (lf 3211591) (lf 1153022670682914852) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 6715389541134645952528) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630151028807) (lf 918839882200711232) (lf 56630151028807) (lf 56630151028807)) (node (lf 7986798663) (lf 1153049057083326472) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552868493) (lf 3219847) (lf 1098979471933243440) (lf 112711552868493)) (node (lf 61026184060943) (lf 954857684640038936) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535523106831) (lf 140747891376140) (lf 44535523106831) (lf 44535523106831)) (node (lf 1657385143260479536) (lf 1153055654421626892) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1543675923) (lf 138546787147800) (lf 9002902928456405270596) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 7822203200455068467230) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002017000365523092) (lf 135250333057072) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304224719069) (lf 7231862348601457147924) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10330428896601853558792) (lf 105558351306816) (lf 9076870070726705397868) (lf 10330428896601853558792)) (node (lf 4094074925) (lf 1135001672419491884) (lf 4094074925) (lf 4094074925)) (node (lf 1135030266232471756) (lf 8559955857719852957704) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3490077) (lf 7305658333195195957270) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4765048839) (lf 3440975) (lf 8560226089090658467876) (lf 4765048839)) (node (lf 15637880999) (lf 7527082309176361648144) (lf 15637880999) (lf 15637880999)) (node (lf 57729796874309) (lf 9298167925027583557696) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638249700) (lf 1153002877862707212) (lf 15638249700) (lf 15638249700))) (node (node (lf 43433863667727) (lf 774698305241579536) (lf 140750776483888) (lf 43433863667727)) (node (lf 1071961176664227982) (lf 98960878764056) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436465229) (lf 85222083657748) (lf 5436465229) (lf 5436465229)) (node (lf 8389566517) (lf 7674584203072756809742) (lf 8389566517) (lf 8389566517))) (node (node (lf 46732801155093) (lf 1008893184392585246) (lf 9076861041537218084932) (lf 46732801155093)) (node (lf 135801968418967) (lf 7822284265248361283614) (lf 135801968418967) (lf 135801968418967)) (node (lf 14430036119) (lf 140750642962500) (lf 14430036119) (lf 14430036119)) (node (lf 140753462083774) (lf 1062930883168043028) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 999903581552459926) (lf 123151745351747) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228309023) (lf 864786790799114286) (lf 4228309023) (lf 4228309023)) (node (lf 17248821471) (lf 6789140484234552836104) (lf 17248821471) (lf 17248821471)) (node (lf 3227943) (lf 9002893895968383074326) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 9076861016248450646038) (lf 1335429)) (node (lf 303139) (lf 1135030262339436640) (lf 303139) (lf 303139)) (node (lf 1153027620231151800) (lf 8264961099116549947444) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990851) (lf 140746615554056) (lf 1990851) (lf 1990851))) (node (node (lf 9740205143287027277828) (lf 3318163) (lf 1153022670817132582) (lf 9740205143287027277828)) (node (lf 15772016811) (lf 918813494055895056) (lf 15772016811) (lf 15772016811)) (node (lf 100344237589254090412032012) (lf 738675560167014408) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590605) (lf 140746883989516) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 26939175854093) (lf 107212987154456) (lf 7674728341350577111096) (lf 26939175854093)) (node (lf 1482805) (lf 5235081240) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 90170355744804) (lf 14430150867) (lf 14430150867)) (node (lf 7986667575) (lf 7674737325460087685134) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832447049751) (lf 1135001675037114412) (lf 1153051260267364422) (lf 47832447049751)) (node (lf 106115288719541) (lf 783720897994670124) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827037) (lf 1099008061853302892) (lf 1827037) (lf 1827037)) (node (lf 3547567) (lf 8560226080294565445652) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 891802890870849572) (lf 4630585349)) (node (lf 12148056197) (lf 6346391609265000529936) (lf 12148056197) (lf 12148056197)) (node (lf 97926090784102505085681668) (lf 9298167918430513791028) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443613413) (lf 8707754990291166740488) (lf 16443613413) (lf 16443613413))) (node (node (lf 5167489035) (lf 3482023) (lf 1153035864956862502) (lf 5167489035)) (node (lf 130303739076749) (lf 918821190502694936) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 738675560435449868) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407344877742) (lf 8560226075896518934540) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 44533509398537) (lf 5235040280) (lf 1153035866164822072) (lf 44533509398537)) (node (lf 134702322573477) (lf 1008923970718318616) (lf 134702322573477) (lf 134702322573477)) (node (lf 14295916741) (lf 1071947981182058534) (lf 14295916741) (lf 14295916741)) (node (lf 206715971502136) (lf 9076870019049658892302) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 963870386419851398) (lf 98966985883700) (lf 1153052360450097232) (lf 963870386419851398)) (node (lf 1564851) (lf 864785691690139692) (lf 1564851) (lf 1564851)) (node (lf 6241820749) (lf 6124958618387998687240) (lf 6241820749) (lf 6241820749)) (node (lf 3244303) (lf 6125057705276382412822) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221798021) (lf 3342663) (lf 8707745998485074772004) (lf 13221798021)) (node (lf 11745419399) (lf 774698305979777040) (lf 11745419399) (lf 11745419399)) (node (lf 98531217821735768159698950) (lf 1135012667535720512) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577798375) (lf 1153051256106614792) (lf 16577798375) (lf 16577798375))) (node (node (lf 7527046280383705464964) (lf 3441021) (lf 936856480001851440) (lf 7527046280383705464964)) (node (lf 61026049777679) (lf 810743593928343576) (lf 61026049777679) (lf 61026049777679)) (node (lf 61029271330887) (lf 85221681004558) (lf 61029271330887) (lf 61029271330887)) (node (lf 1990771) (lf 1153002877996924942) (lf 1990771) (lf 1990771))) (node (node (lf 10134659219) (lf 878297595452440606) (lf 8707800059272789360708) (lf 10134659219)) (node (lf 65424767508503) (lf 810734799580200990) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104422856248672326) (lf 936849887965347896) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139104664527037) (lf 8707601874500905631764) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 172045) (lf 963875879145463872) (lf 1153056760375722092) (lf 172045)) (node (lf 8389107757) (lf 9298122878036193493036) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 6051207670890045292552) (lf 6376054815) (lf 6376054815)) (node (lf 3473695) (lf 882787994900496406) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355786375) (lf 3375445) (lf 9076734923155465437220) (lf 13355786375)) (node (lf 15637717129) (lf 8264952072126085890064) (lf 15637717129) (lf 15637717129)) (node (lf 12101532530700077023300) (lf 1008923970718318664) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15906726091) (lf 7305649320498383061004) (lf 15906726091) (lf 15906726091))) (node (node (lf 87420906365067) (lf 810737552788455440) (lf 1098992666072973360) (lf 87420906365067)) (node (lf 4362477615) (lf 1008905279020367896) (lf 4362477615) (lf 4362477615)) (node (lf 6510223439) (lf 1044920335634071572) (lf 6510223439) (lf 6510223439)) (node (lf 139104664576181) (lf 9076536752677232869390) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117110136283283) (lf 1135014319085289502) (lf 1153055658179723332) (lf 117110136283283)) (node (lf 9076653869361651925142) (lf 86866653675550) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101255893) (lf 1071965573368102982) (lf 15101255893) (lf 15101255893)) (node (lf 17248821441) (lf 7674674278363839266836) (lf 17248821441) (lf 17248821441))) (node (node (lf 253969) (lf 112163272900684) (lf 253969) (lf 253969)) (node (lf 12953575583) (lf 7896071250339426730030) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564942032) (lf 8781388844198808289288) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3375405) (lf 8560181045397803286550) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 1153056754604359702) (lf 1335431)) (node (lf 1400995) (lf 774698303697911824) (lf 1400995) (lf 1400995)) (node (lf 140750441906360) (lf 7822284277342989189172) (lf 140750441906360) (lf 140750441906360)) (node (lf 7852597349) (lf 8560117987306438590472) (lf 7852597349) (lf 7852597349))) (node (node (lf 1138699) (lf 3514795) (lf 8781532975879558823974) (lf 1138699)) (node (lf 24741897609229) (lf 1008885487811280912) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114897932) (lf 882790748243132424) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135037413930598604) (lf 8707691942095406694412) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 44531361898505) (lf 95668450738200) (lf 1153029269094957112) (lf 44531361898505)) (node (lf 64324987412517) (lf 138546787188760) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430134419) (lf 936838890701586468) (lf 14430134419) (lf 14430134419)) (node (lf 16577880247) (lf 1153030365788028942) (lf 16577880247) (lf 16577880247))) (node (node (lf 84023517546408279781031942) (lf 107214061240366) (lf 1153056757825585222) (lf 84023517546408279781031942)) (node (lf 105565532897460) (lf 8264925065921484406828) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827027) (lf 1099009161364930670) (lf 1827027) (lf 1827027)) (node (lf 3227913) (lf 9076734914359372414996) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 1098968476816900132) (lf 2483200005)) (node (lf 125905692565637) (lf 711647910793822224) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377247941) (lf 9298023804341949300790) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 8560226073697495678984) (lf 16443547813) (lf 16443547813))) (node (node (lf 3020005381) (lf 3277175) (lf 9003074048749571244070) (lf 3020005381)) (node (lf 1062944631225090188) (lf 1008893184392282136) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8117504253868195217548) (lf 882790748511567884) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449944145) (lf 1153035863212032012) (lf 7449944145) (lf 7449944145))) (node (node (lf 114908697059465) (lf 116561319460888) (lf 9076861034940148318264) (lf 114908697059465)) (node (lf 134702591025301) (lf 6715389548831227346974) (lf 134702591025301) (lf 134702591025301)) (node (lf 117112149942421) (lf 101165472088112) (lf 117112149942421) (lf 117112149942421)) (node (lf 2072701) (lf 7231799298206673846292) (lf 2072701) (lf 2072701))) (node (node (lf 31337759301653) (lf 1008913530995081268) (lf 8781713156148537688168) (lf 31337759301653)) (node (lf 1466523) (lf 954857684640268332) (lf 1466523) (lf 1466523)) (node (lf 761933) (lf 1152999579059339272) (lf 761933) (lf 761933)) (node (lf 3277077) (lf 7305649325995941199894) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1543577607) (lf 3375437) (lf 1153029267752779812) (lf 1543577607)) (node (lf 15503515783) (lf 9297933711458680799248) (lf 15503515783) (lf 15503515783)) (node (lf 1035945575395639430) (lf 954868679756595264) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 1153056753664835592) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 3383707) (lf 1098986069003108400) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 918829986595848216) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100948774286038799349235726) (lf 936833944174329870) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16443662515) (lf 7674521152677973508110) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161207443) (lf 878307491057238046) (lf 1153035866970128452) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 819741998432305182) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12618104422856248573974) (lf 140749837656120) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153060608667254972) (lf 7674593213570546450452) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 1279072875734794252) (lf 1008913531800387648) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 16980123837) (lf 810743595673223214) (lf 16980123837) (lf 16980123837)) (node (lf 15101321375) (lf 7231799291609604079624) (lf 15101321375) (lf 15101321375)) (node (lf 3178789) (lf 140747555078166) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208417415) (lf 3539285) (lf 1153049058962374692) (lf 11208417415)) (node (lf 127554490237064) (lf 8264961079325340647440) (lf 127554490237064) (lf 127554490237064)) (node (lf 5302214667) (lf 9298167931624653324364) (lf 5302214667) (lf 5302214667)) (node (lf 15772246187) (lf 1153011673955860492) (lf 15772246187) (lf 15772246187))) (node (node (lf 96217938927759) (lf 918841536031588368) (lf 1071984262045827120) (lf 96217938927759)) (node (lf 3288702993) (lf 918834384642424856) (lf 3288702993) (lf 3288702993)) (node (lf 5436448785) (lf 140747891441684) (lf 5436448785) (lf 5436448785)) (node (lf 139104664330421) (lf 8707610878401625505806) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 116560313360530) (lf 819749701120606252) (lf 8781587036667273412678) (lf 116560313360530)) (node (lf 1515577) (lf 918821190637289502) (lf 1515577) (lf 1515577)) (node (lf 1835220) (lf 1044949473161969744) (lf 1835220) (lf 1835220)) (node (lf 3187075) (lf 9002839851673342902292) (lf 3187075) (lf 3187075))) (node (node (lf 6509813785) (lf 1135019269370642508) (lf 6509813785) (lf 6509813785)) (node (lf 1564855) (lf 1008901980485648430) (lf 1564855) (lf 1564855)) (node (lf 1892581) (lf 7305658325498614562824) (lf 1892581) (lf 1892581)) (node (lf 3522861) (lf 8560226081394077073430) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1597579) (lf 3178809) (lf 7305658340891777351716) (lf 1597579)) (node (lf 10773132750418740527108) (lf 864770297587499024) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 680003) (lf 1008905279020531764) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 7674728314962298044424) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624254603) (lf 3309923) (lf 8781541983078813581350) (lf 13624254603)) (node (lf 59926672416781) (lf 9298122862643030704144) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871749) (lf 1062934733338279944) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298226494919463764140) (lf 8707745985290935238668) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1140957193) (lf 105557613084696) (lf 8781541992974418231352) (lf 1140957193)) (node (lf 64324987297813) (lf 1008918473160097816) (lf 64324987297813) (lf 64324987297813)) (node (lf 46734814781461) (lf 1098968479434702884) (lf 46734814781461) (lf 46734814781461)) (node (lf 1112522164304265398) (lf 9002947934765865107470) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100615985488007) (lf 107214061289518) (lf 9076843033735778336848) (lf 100615985488007)) (node (lf 516147) (lf 8264952087519248678956) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 140753864188020) (lf 1728667) (lf 1728667)) (node (lf 3457291) (lf 9076843000750429503508) (lf 3457291) (lf 3457291)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 7305739405685070168100) (lf 10000343173)) (node (lf 30239724199943) (lf 7895918111459421437968) (lf 30239724199943) (lf 30239724199943)) (node (lf 1026932878448541828) (lf 963870381587415094) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274567) (lf 9076734907762302648328) (lf 7047274567) (lf 7047274567))) (node (node (lf 112709673787531) (lf 3449251) (lf 882806686598234160) (lf 112709673787531)) (node (lf 1433647) (lf 864785690750451736) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 1062934733606715404) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315726385) (lf 9003074034455920082956) (lf 7315726385) (lf 7315726385))) (node (node (lf 114358941237388) (lf 123156241842200) (lf 7674737355146901635140) (lf 114358941237388)) (node (lf 9002857885867424759972) (lf 8264916051025648255006) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295802005) (lf 127553751547952) (lf 14295802005) (lf 14295802005)) (node (lf 14020088513050675216444) (lf 8707538824106122330132) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1677893641) (lf 1008906378532118582) (lf 1153052362060709992) (lf 1677893641)) (node (lf 4362575925) (lf 7896125292435443646508) (lf 4362575925) (lf 4362575925)) (node (lf 16980386013) (lf 6789068426640514777096) (lf 16980386013) (lf 16980386013)) (node (lf 3490073) (lf 9002749780780306956310) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617368583) (lf 3490125) (lf 8781541981979301953572) (lf 2617368583)) (node (lf 12416508069) (lf 783705505234534416) (lf 12416508069) (lf 12416508069)) (node (lf 40136939708425) (lf 8265096213702441074752) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 1152999579327774732) (lf 15503777959) (lf 15503777959))) (node (node (lf 43432789794827) (lf 734173610343907344) (lf 1062958370958917680) (lf 43432789794827)) (node (lf 855780147877691534) (lf 1008901980485435416) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100949364644899552838074382) (lf 1098963530759962638) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1108019665060905138) (lf 738668407435853838) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 3556941843) (lf 86866653634590) (lf 9076843027138708570180) (lf 3556941843)) (node (lf 105015777091735) (lf 9297978755151535980574) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134423) (lf 1062957274601717828) (lf 14430134423) (lf 14430134423)) (node (lf 17248936127) (lf 882786895388868628) (lf 17248936127) (lf 17248936127))) (node (node (lf 105014031999119) (lf 5235081283) (lf 105014031999119) (lf 105014031999119)) (node (lf 1135012671898681516) (lf 819750794927980590) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1843297) (lf 8707538817509052563464) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 7305793441184017317910) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3473751) (lf 1153052357497307172) (lf 1122313)) (node (lf 1400875) (lf 7822284257551779889168) (lf 1400875) (lf 1400875)) (node (lf 1053954476615417994) (lf 9298167937122211463254) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7315742765) (lf 828739301008605196) (lf 7315742765) (lf 7315742765))) (node (node (lf 711647915559436422) (lf 1008895936393117712) (lf 1071986461069115440) (lf 711647915559436422)) (node (lf 3691421747) (lf 105557948629016) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556881) (lf 882790749182656534) (lf 123709085556881) (lf 123709085556881)) (node (lf 1135041812513849524) (lf 140747018207246) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1237015) (lf 918828892922937388) (lf 8707908146763358076998) (lf 1237015)) (node (lf 35737953558553) (lf 963857187447881758) (lf 35737953558553) (lf 35737953558553)) (node (lf 1007709) (lf 1107999867945271376) (lf 1007709) (lf 1007709)) (node (lf 3285391) (lf 8707745989688981749780) (lf 3285391) (lf 3285391))) (node (node (lf 794649) (lf 138546787237955) (lf 794649) (lf 794649)) (node (lf 1581121) (lf 9298077843139431333934) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 1153012773199069192) (lf 1876131) (lf 1876131)) (node (lf 3457327) (lf 9076734915458884042774) (lf 3457327) (lf 3457327)))))))
set_option maxRecDepth 524288 in
private def p37664 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x146c2a0856f08ae489c35782bf05ba10b41bb8274885b1e343c88783039e10b43618f60885b106c31f84610d86198c7aa8f5f0422019c216921b048d1e0e42086c30f063982420c6c31d051e0e3c186c31d011e0e230841b0c3200e421688410f061f7c3618e690f7f083c11147918f22073c7498e791d3639c4751839704221904033861900720d248f447919ede3e147ab8f7b072e106c31f821100ce186422e8349259e10b23c6c72f117622f446187870f121e3446588ab0f7e1cf413a839706ea05fc3628791039e3a74752845b1842058c58b47919efa3e1c0e3845b162d1b5e31782ad07761b5c19786fc83d71b8435182b307520ef41ec83d50dfa1c143b986030c1e15042b792270d5e11449638009001a1e4413a824d05ba06b40f58e8d25963dc474a91251fb606cc09392c4a5974b3496586c3024a3a4a965ce7f024e430a746d2cb0e4a4b349688e8d024e43c2968c6c3024a3ad2965d2cb080a4b44969ca3503da287a3c8c3770f214b3e90d82488f234b3c96592cd0cca1e42965ce8721d2434486e812708b64b2a967d2cf0e5e22ec45e87870f12232c45592d125961cf454c84ed0d891cf6398873ca5a304940988eaea59f4b3409281311d363a8c22e8791a3ea1e42966c665259747d453c52c7a58e0e5c126827706ea4b260358094a58f09d413e824f01294afe08f812d02563a1279ac1bf0372071479a52b7942a07c450f40c18eba18bc3a286970d320a4c24080c701920abc25180c109660ac495b85a3255e14c437d52b783964adc3078611257e0092961c2df0d5d4afe301875f0eb61d7496086030b3e4afc961866704ed1cee398873aa58b28a450e818f14294b0e035806f0ada15ca95fc6f1257e489c13a52bf8b3e0edc913827700d64afc1ba876f072d4b0612786aea57f01ac037856d0ae94af667781bf036632740358d0499c3338464681b3191533860df81b919c14aee39883cb0e794ade1db875b0df61bf428d8541061e0cf41ca83910ee615bc95b92b98c9a199a95bc1cb039206ac95b8d891a7e35dc6778d05026206cc514870f14394ade95b8d5b1a2a33b420c86190072083c10f923908694ade3618d3919ce33f423381b323ea2bfa95ac4190c32119c21852b38f521f6a958c6af050e0eea29ac7450c5e127c256875d0b461b5429a86faa55f1b542d152ad8dee1d52955c14f02e94aa61fe81e681ab17741fe876681a3034400580d4a54f176438e8764a54b1bcc3768612a5430f3c343874083cf07240f3457d87e217543b787650caa0f5c2df87570cda05f224bc5d525411246248857d092d169e2d385e2a54716d434091e0a5431dbc94fc3f10ecd4a7691f87cca53707ec1008b08882f17143ab417d8eaa1d5c369862f0c2505de0bb800d02f9105620b83a708294a66026843c8ef7001c3bd87788f7b19cc23f445980f211622b5c8bf0f791166211856b0cb6116294bc3fb0ed14a56315843aa527186c1115291884649ba947c5410ae14a362b28456a5171b4c1b2871ea5130c2c1dd528786060db2942c14f035920864518820a4e7108c93952838842084c0278024a503143c2d1527f850e0aca93eccdd0b4549ee31c804f087d49e64478840a4ef231c3ec52758da61c7a939c56708a549c63289268a4df159c22b47e180960cec0bc47858f0a1f82053c1cd014d49b605180fea4d7108c229526988461152933c65724cb197c170525988464962931c22b004949862dc85ad17a11f3e26b878b0f9d497e26b925da48e232292dc25d0cb219743b452598cbe115292bc21504b949560a781a690c7218c46b8890a4a7182437e525188461162927c4230cbe1162926c2150cbe0972925c83f0f5322d43d452498fde491e46b88628f6f228c3db48118b7a12da3c7c78f102149162df83db0ead21e6463883c90d3235c43c478b8f1621a23f8c8cd0fe1490e8ee8892a48321e446b88c89103225c440523f8f1221f291ec881112e206a91dc817117e219a91cc841111e1f7a91bc3d524391f0e40788bf0f8548d6143920ea46707240e680fea4631b9c1e5873ea45f19b434c522d901e22fc467522b850e0b82914c64f0ccd489e31486fd0c06199a912c7c711a5488e8ff868311a21b24456c78b115947fe1e691fea4430f5420652138792484a90fc21704320eea90ec2870571486e3f188c51075486623d85a2a42f0f7434a8758a3e31cc48f8521580e203fa909c7310b721b9c39f47c1919a1f02908d1f7080d483e11483d90565483607d81e8a417055c0f3480d919a2032904c425084e168a903c2ff064948162868528a40714342a951dfa3be1b32900c683054d47fe2dc86830e8147f618191fb850e0f641dd51f98e620e1c37384070e7a47de8ee88308f2307ec57f45798e620f3c34186c9114e22a43c8878710c6232c3a0857923b528de54480e7146d47d60fe8201144147ce17f8358a3e316e439f51ef8c9a47b63148666a3d718d422051e98446092444dc7d7020b23143f141038206004c08248378f1e20da401c78f10051dde3bb889b0be91ffe45787fea3cf0b5445387f991ae1fe28f2c14f0049478e0e481e8a3c31b243a091df9152477646688ca8fa3225c3e851db8afa136a8ecc39507a610328ebc3a1054d1f1e3c687c69d673ac474286b51d65475617786a50d95474e33c83b90b45) (ReplayFast.packedGroup 6 0xb7a9d8c17f208209a4810834b206241049d7caf52692101457f53ad8e4641ba9d5c269208240c4202902114422bfc0998ee705862b549d4c3ed081a4e9e1d582dea6930fac1b583a908191ee646287b88d4f4d2435353a5869609229c8c42127214e2e29f85412716412a9d1c56906ca06aa9d0c3370a821c02970c21125c14e7e19b8176a73b051c0ca539b8ca24a429ccc5130b454e5e302860700494e5615f8100a727106c1aa933526ce4d3e9a7884ca7230124258843ea71f12bc25085a2a71b15a40d6528d8a4641b2746c4230c9e4a32353d0671d1a1a9a9c5c62120d93a3693885f120b2016c9c486530c9e4084837936b1d194e2630a8666a70f06fc7a553858036034a353d06724e21a9a9c1c21100b24b8632492e0811f19b434d408d87f60eea000c08d0002023a388c66d0d5d1a9e83386a70e214d169a28745050e483c350478788421e1a353c6a720b14e063f188c50f264dac04446a780b6106c9b580890f2a1e743cd8793118e20b444788c5113a213c3f5937d2042084432592db048e14d4837864f26c61b3c2fa86a726bd4d0e9a18696a6ff189c333537d8c4e4dda9bdc6d30e8a1bea388d06724e21c42962d2c510794de6108864906aa0922388d06920ce1c4482c53738d5e41aa9b3c2110c960922388c05b26d602243c988c526f241049b9871126cd4de69b9906f0c8e14d4391902120da18a49bbc6530ccd4dd628d853f0866412a9b9d03126e341c43ad86b520d54dae013802f00564daa388d06f0c96084420d87950f3a1e6c463882d111e227442787eb089a09241238711057e17d4334866b20d61934357536f87fa17743b2536d811a02240da8027005e4dae7a5904b0a7e4da6210862b08814d9e1339020a6cb0b0c1235363883608443258249089a0d242a4871ea6c30afc083535fa0d64d763ad9070a6b70ff49acc5dd03cd4d5e00480190c6a14f422053558a7e05d29a9c541066e05e29a8c71f0caa125a9a7c88f0fd54d362cc84b4a697117420c86b120d641c49a687ed105a213c99a934aa69b4cdc9a5c75b20dd158e2b1855f0b454d260959030a68f0b1412353458e8a1a649a1c6090df54d0618e816ca67f01ec92c533d8da618d4309533b8c6a14f43c451eb884247aa99cc1b901154cde1aa9324909700b40148e708327106c2268193263e212a99ac6470a9a113222bc88f0f350dce32d806f08ad0dc61b883af06e54cce02e81db03254c961089324a6630844161824701d24cbe3f3932d916a1eba995c00d0012069a994c00903514c9e1088247259e022a992c64100c60922228c42308a14c8e1088147036e0d2c1249321832a1fa498fc8a30f750d1e03a845486870d1c1d48342a63b1594228531b8c56199a382c3c5077e0f045d041af87ee1d920d5c1af002a06aa37fc14f02e51a8638285fb0dfd1a7635085f90d394c661d3876b0ecd4c5e39885b5016a4a8434382a7262b23443f9c8af0fe54c4e37386e918c11fde41c87f6a6230a0416a530f8c7208ea986c36906ca09d229bc5370b454c2e27882f70af1232e16a88cb119a1fea984c09d01954c1e36986fca60b0eb41d381e98bae07a21b0c36106ba0eea12ec3f507f20972981c3f306d54c063088024a5ff053c0d452fd89e2036c3528f1c8447083c01982a104454bee0a78178a5f343ac87686b121d1482e0e4920b0b454bde32e825ca5eb0f541f88412a5e3080c97852f387560ec4209482b874a20e44154817917e205a978c1fb03de2ada94dc20325354bbe10081fb03de2aaa976c09d01994bae0e680cca5d3144436f52e7813a03fa972c217051200928f0c05b23c14b8e8ec8172a5c30d3412452df87da103296ec2bf0d5d4b6e32592d98836112a96bc79501114b5602c80671c6122de1d683b905651dfe10a86590c251c4e3bf88b70e254b4610881b906aa021412492cf820a1e4a966c1570abe146254dc26b056529c654d8a710dca29aa54dc6e70dd22a6a965c52f0f114b1e04487d98fb24b164638794901322d440451e98a5e168a746c5351d1a02228f0c41b08963d5604488451d1b23143c94e798a4a39864678873917e21ca45ec73123c11e262108043088114d620d82110fc62114124870f0899030631787450d2e1a6406084b10eb614d43c4853d0e0a0eb41dc88bd0e4a0acc19a8d4f0d8634da45ecd7f0d86351a3c4c4b10e8a18bc3c4853d0e091e263178789257232f23c4c7450c5e1e2429e86fb0c06199c68c833b039e33ba3c4c3d90772086c1594787809a11020f5c383071630c2060c62f0e8a1a5c060842d0ebe1d6c34c86e10cf61a8c0f583ab076a0a1c15586af0c06193437d86fd0a820cf474691d90ee615bc0fe8786844f083c91c82268f0f0ddc3c38665189e312c1c88e791cc230c23c3c72f117622f43c38789119622ac73c86c5189e13b462e4e8d86ee3a341e88e7911961e1c41888bb0e5e199456a91e905de3d528f4ce951eab476457f4e9587c6101a746cae123b20e443b98b0b15fa15bc1778b31162e1c3c33290fa9cf316e439d4e618e1e3086467872b10831e2445e4791878a1cf23c6c41908611e0e46288448daf07cc552442d8b2a168425b41eb81821d7c3ad875d0c5e1d1434b869905261204370867b0d461b5c15981eb07520ef41ec83d5028604fc37e87050ee601fc03486030c1e)) (q (ReplayFast.packedGroup 6 0x4e6a3d7c5330b451de6031932288ab1944220c42308a9065e0cb90670ca2108c220845580de1152220c441204237ac02c819720ce1de403c80751f723b9c3d7862b209600bc3f1906f0c92044c96847e3a0ce065c328842326391ebe0cb90670ca2199a3bcc19724e2419a220d067032e19440efc42300f611520cbd06703be37ac1389059032e077c6f5806d2042192c0348ee700d63ee4029841b20ce41049dd87ed105a213c220864d0c9e41ac83784d30a9a113a220d0312082419c3d7906f0ef211023d7d0670882189c9b890688883199c83341df832e014c82c81df20ce117c825936b0f6a3d2c3d7863b0ca61934327902120d641bc1089031058a207c1238fb90fc601c44628ee70f2604547384197a0b211040cb47ad918a1eb2220d06704e240c40ef90671bd6016c22f936b20961ed47a584410c76194c326902120d6084416282470fc623143c9812b1ce306fc042481f80b606d40a38804888311046f5480586aa15349909366832f065c82c47d38a7a15ca3dac62b0f0d1ebe82c8441a64e419a0cbd3412042192c03382112082106c833903126da37ac0cb87b50bfa17fc2fb85f90c4e41a42208ee705864ec412387e50fc61f9c46388c5116a20f440287af0fa6207c7a5814f007e009404b933101d60764269925520d61abc1fb828d05bd207e315904b0c2a4a3401c84348fa7101434282fa8883419c3da862720d218ac82585ff0bfa4d049b68deb032e408482090310882053c01f86a7103e009408481330fca025c73888c7006a0a7c24587a70175110683387b50c5241b431585f70bf6065c9a0936d1bd640848209031275a3d2c03385690ae615d438f85df0b760d242a393670a261f8c0d488c503b21f4c22084050382042410647b5a6824db46f5819720424104818864b00ce084420d90670f6a3b9c16182470fda1f9c41688b5109e1ebc9d886670c9a193c83584d3089e03b42a481d9035606a40aa836d07d60fcc2028ad325fe07047a553b18212043c04a803d1ce11ed69a0936d1bd6065c8338d150f6a053c01f86a70cce18143038025014603bc97f85630a7641c42f58576903f019c9d847b5a6824084820903100ce419c7a5922920de0d3497087e3118a207c33384050382180c326838d20d61c8c187907120da1bf43a286b520d1110604a803d08811e6e2ea85ee832f4d049b68deb20424104818864b00ce106c0ef90671f720d2c9dd87e50fc61f9c3f488c7118a22d4451883d0f6a207c3d787bb2766185431586290c4e412c83690690f363d2c353810927723b9c16181db266203b40028445032d4ee60998e710376101401a848b071a1ba421a479b8c5241b4315904b036e4a3401c879aa7674d048108067208240c47dc93bb0fd2228c3dd87ed105a213c9b68deb0c96106c83393b320de0dc42a69323089e3d2c01f86a727723b9c26992b920d54ee61a590670cce1814303864d037641ac0ca82c5028a4ee456853b3a452419a9b6c07f04e54d06833934104d237aa9a0d0670ca64c9e99381de8ef318a43bc47878a7e1e1a411c8d710460e92993c45f2636412a3cdc1472681077e83381df264e01d4773806f1bd601e47dc807b2042014c00c90310ca204549b6879b111e1fac9b28649263a41ba9b1c65126354c9e0ef9067264e09c49b15381955a4ecc56a5363a0ce077c6f593bf204241643259363206201c47738053022a4e049b2c21126c94d8e6f58fb903724d8a9e3c12b00014d8e6f5936b00a6022c3ce879b105a223c42787eb26c54dce28d8572a6c7014c7dc905908364cd4837864f277e40843258211048e4d8c81882bf0c120b149b9528d8c5618a4946904aa77f099c99353b387f2078a993d32700da01a40358fb9208206ec81090411f720d2c7738af520620b0c9d98ad4a64f41646f5904100a64efc03b807120423b9c9b581c50c96106c993808b057e0b3c3ce879b20d620b4447864d109e1fac22692e126ce152483783490d5e182438f53bfa6d641040298fb9277e4f1c81053bf837a4efa9e3d0411f7206f49b5841b00a601cc7738113010e1e74416884f266a4f0c9afd35f20dd4f16313808ea787190c26992d8a783182435753bf81164b3c9ddc34b26cd1a9e01f809483bf077c3538deb021240c49dd8094a77b0fc48ec53bb807a049473841dfa0ce49c40ef53b981e200929dacf4b208241b41a1831d15cd077e3538deb20ce09c40ef537583663d2a53acf4b0883073c73841e9884211020efd05903be09a48109031208229d404981bb03d23ee40e08f4b27164aaa53ac09507060e2c1c4803f276a29d20f4c06703763ee40f48e7103823d2c0a7937527634d9c9708349271a41ba9bac64b00ce106c3f287ed118e20b441e884f089a15242b993750a7e00d482541e98c96019c108841b1a2a04cc77381c105863d2c123814f0fda20b4427844d0a9215d497f81ad07ea07a29d5d2d9109303ac996884883bf41649d593b103be3ee29dbc5f90d5d1de6391906c83bf09a48108e71144240c482080930ef23b9c2028aff276e0ebc1d381df07d62bd492a837d067a2b9a9dbd0412062101457f91d90dfe073c7a547798c96019c108841b0586026412393310fca1fb40ec88c7105a1de4427844d0a924bfc0d48f4b028a00c400353b594ca29e418183d306794ece98183f3076a) (q (ReplayFast.packedGroup 6 0x92e108824a84870844121444d88361132123c211048d09161088244910b0fe490648838e6247fa41cc73124611cfe398873e889f106c22747418e621d0204dc8390135207641c881c8f9320e43e4479f912e1e7a435c8971129217e44b886a905b225c42f479d905a1e723c0c88f0f012136447884c8f63223c3d847ab911e1eaa3bec8af0ef92176457885c90ab22bc42a414d917e0532429c8bf10a5203e45f880e8f6723343d947a1919a1e8242cc8cd10b1209646b88249027235c40947d5916a1f523d3c8c70f4d1dd646287748beb22842fa4829913e17d22c6c88d0b19209e444858c904b220c2c647b3910a16321d2c82907491e8e41383a48f4320941d2414d8f66053204dc7a301351e7e3d0809a8efb1e7c04d40078efa001a3bac775000d1e063c08006a0d7192c03384c725b141a632b8450a0b301849e1504b80ce4d9a1b9c42306e50d1e211834684bb085412e504184264c3a111c61f044540c621392cca043019c96d4fb98baa4c623dec4250f793d2e21092989a2f0fb49104d1580f249ca451c4212529222e03c929082b3072c0ac4291842e0a4223fc42508fd08ee109823a887b108421e430d84320c3228cc4270a3107960e481e483c707240f1488787a247c221fc421087d10ee210843a908b0fdc953483d80f649323ddc42124f519f62e292168a3f01840338edc832b12a421f41938a3e41640c98067204221140ca82652619147e28f884488a701ac93942bd81de00920cac845032a01b47dc867d00ca496482c42b7856e0eac15e41959f7240840ca883c832f16341d288871115065642280630326065c218906f032a1c8483681b326da3d2a0cac84500c6064c218906f06aa065c99287e911461eec2298195028a051c7a5803f26a64e1a229c84500de108c2a48452907b3ee48109041032e018c0c9884508624a32384c01b019519f642281930a3f065c28f853580de10ce32b92688863108c2b283728327065c33290310e12064c820883d1e9619f40cb90590c7e106c422926f20de1c84838906d2676412c01c843320421ae429a906b118a20ec21886bf09024e2c834487d8cda1a5a219c87d03271c240bf8193032e416431f88451a2e1c9c392838320da19f499d904b1a2a4084219936708963d2a384c1931f724dd481881970cca3ee4384902126424162384c8450e12065c39387250d7e41b4837907120d215049bd487d90fa41028fec631272129d62eb8574913b0fcc8fe4887912e20a2367c30f02f119f642281970c2e1864836933b2095064e0cb86650326416436790210866410441e867c8fdb20b43f6483d908a00fc0cb806b029e4d4c836872120de0d942b492848d9f2114367870984ca4102367c1930867065c393872520da41bc838854126f641a435f90308327065c332819320424164219867d9f72065c9c9936b206110ce7a5817f032e40c4219906d0e424daa219c845206208440cb863f08364cec825861900721c242268847118e227441e84330a361afc83890690cfa18bc3a286cf0df51c268188211032e18fc3849367048e1c3c9af4709908a4cec8258039032e186431f8d170fca112c4638709113a20f433e90708327064c43ec265108914860518100832741040cb9059108a064c22e904b2676221a0c9d0411e96065c82c863f1a2e064c7dc8a7520961864392906f0ad2112c9ae86550a3f41ac35c9030889700e420d87e50fda231c416883d109e10c4219844d0896148428f85cd08ea163443e8552a61b34548204ee78016040268ac197251a065c3308569261a19749d64a75908a4cec9da4193a0823d2c82c8845264e40840368f4b028e05fc820819720b218fc68a9327204229d477381db03261534837865d155a4bde10a825d03c529d642292f7026629d2993c197083621149c993a50e4e41bc3f2906d118e4cec41e904b0c3200e49a5843320d2146c9bd9070a5ef065c3308275042a40c482093c715ea0d3c83792f705ba4c9a9e3ca21049a0bc456a531d8cb64c72438c8cd10e14efe95785a302ae14622a1c07b249d14de2a18536a73f08441678246a6db15049cf467d832e106430c84310bea1204334867d20d218bc9b653b9883210ca9aec197275a4d741a4836920d6408431e8249842209229d2c2110c824e929d9c6550e2121164229030a763042c04453ad832e1c9c38f86d320d94dee317937aa6bf0b149af534784224d1a9cdc53f0ae5221e393906c90fb21f445f8886a70f1c8483653418c824d92990d39324de41ba946c72520dd49be9a08196908b065c3308277251a3ee403b88451bd7108c32f926e908b065c330827d251a3ee413b8deb108a416293ac04d2555211602d819708ca18fc20d836300ee49d49908549089a21144628793037e3d2c0958089004e00bc82593238a7e4aaa990c1ad029e4e1a93ac05b032e119431f841b06c601dc68a932315ea249c22685490e1e4c842ba8573035a06ac83785bb001a055c2eb865d0e3e49d42d185470bf629d4250843ea51b37ac0dc928ca71718bc9b8c66d26db1d1434b528d9bd6065c3308277251a015c0cb841b08ca4c8c99a936ba0de4d06838875b264f1ae48355321a64215ca991c19708ca21144628793278d4c860cb84650836146c29f938b209600bc21992c501154a3699f9058a0cf4b3c04247e380f2) (ReplayFast.packedGroup 6 0x164c25f484f8c96019c16284c5109d3ebe32580671e9b04149ca82469ddf0b7432c9256857b053c15e92fe8f5f14ec3d74eed828e06dc0c8440f87d6103a424c06120b20b1c4244ee98eb64142772c6010d2d03b602e80ec9dc3193438841d58c3a026401a829f0176492c3c640ed83b603b20e9c3f70775065e0e981d5032d30fe5bf8183187d3b462df87509d930d6c0d64c3980be4a320c5c18b0ef5211e1fe87798bba478a1b9c5bd09690826336889e8237064c1049293041209a40c98847023608243bc806d249e09941b9902f187240fa635c035254d30e60ed81bb080a2ab49a58afe8ef33eec3618fb08413046c42382090ef209c476e8ed11dc20d2c76f81bb275d0dce0c984c706e62c3a5b8c62127711de60c98847023608241388779098e3ebc5b88271203606ec5874b7180c249ec9a2902a8ef309c4992901f205e40fc1618d131f6e076c0dd938086e731ac0c3818518724c8c5b7420984123ba476f86c303250826993811b108e064c10484c724b508260c9837303b6496c587877903c64cbc1f782088ef32dc40c3902120461b0c80c43739f6e131c9ae411b8326046c1b98edd00da493c13492f686e7211c08d8ed103260dcc992924d0f6a3b2499d8eed1dca192c1388ee1068606dc18e8779088a2baa1b9d2f71dd24b441b9933b1dde1c84776411b823609a408d806d249e064c7a38043012a064c9278f4c9f670e9c1ba4f4980863d0e315843e9e670704575411b832613b40c98847264e4b6c138811b1e6604fc7d98f49203e406c22d81bb203a4cec3da902706864b2c7a14f4983264b6c08d8271264e211c7a4903f20564a8c9184f498326211c99392db02363ccc09f8fb30696017408d81db1e923ef4161902f08b640b27ded2b501d93d260ed81bb0696017408d87b523fa3d24325888f259a1fa47a2931f028e06427d9d33d1f6247f43608fbc9e673ccc1388fb3203e406c263936c9f673ccc1388fb3098e40fc817834b0376101450e9349143d3ece799827124de3efc8fe8fb31e9149be9b693409f7f09c43da926f1f67192c9b6902b25464b32799c2711f664cf47d8933b0f6a04747998fbf0686070450d53198b3217ba96dd32703264dd4423931925b64e1c08e81db09da4b329c3c6410c96416a9bad01f08c2408a9b6c1bb023628929b5c2c320694d9e08e92cca6bf076c554529384d24a4a9a5c3ef03c53ebe030934b1f5d4d767d7805f1f6e4d2e93d8fb0a68b0d2c8105341a07e116c81e4c038c564ae25efcc03031e2f7a99ecfb708b63ed299ac59d096d4cc62ee81e49f7f3ccc7d9831d1f7d4cbe2eb81e48063051c01880990ef547ae2a291eaa64f01bc935532580de4802991c3f503c54c8668985a2a6333eec2308fb6a547076c7d952958f021faa53ac4870f19211e0358847001a06a40d683f514ea478a926cee508b63b8a918c64b25993d1e951905b08ce4122423c06b03263d1c935884704d209c4815901b1dc240fc08e864b00be0b0c263824724f61f9c22d932d207a03ac3158099087e39ac25886c12089211e03581931e8e493404a813f108e49ac0c9929524b5410e04f84a10f79211e03580950212211c13290430d8640aa423d26b24b648c480c902106924a14423524d80d6025493581931e9b3d3409f5231a462493298bc05f26814c3e3208246a463496c36190230c964b349189020908f211c817530d8cae494297bcee908c23b927a6d2db24b61b0c7a6845b23fa413296dd02f08c240ca968cee908ce3b8a966c05f0586091c99780eca04340849a7904aa56b4cbc12152a7890e4ad2951c46108b6413293dc64b0586213e4279020a0eb18c421f4f4d8d861b048394f49a4f640ba7a3c06b03263d1c13490751e9215d49519295161e07047a286c31e994a5626392939dbe49363618ee8a0eb3d1c1348193249a118422d8ee9209a131c99d932320ea0ddc7a6834303824b2a926c06b1e9349ac92d4f4786ee01ac0c98f471e9215d4951929303822c3c2638edf080a4932949c51f1e8a3b247a1928da0d6192c161884e84132c3c624820918d93d269358377205e10142ba92a31e920704926d28d15fd3d1e1bb8275032601ac964813f254e15d4951845b06ee49347a392951d913d1e22d8377098e4b3494981c11e8e47f43608f4ea59b0ddc7a2902d03824cec1a1903725970c74575524d880a4934687902d207617dc21f92cb094212bc2f385a2a54f0ddc935902f080a15d49518f49252b070494a52a3829e4bfc0d692a187ea4a662eb91e2a52b13b4949cb03251b1dbc20a527b8d824172937d26f1cdd49ce26384c51dd549be0e78f48a06b03ac9978246909f213c3f68246908f3d1476f903300c21af431f92d9206a211c8fe8879205a186401c93732771496e81786c320b54936202931b205948c60ec9223869206aa90bcb09241b07c455b52018ca249428ffc0dd0ef547c63179344a0e348249df506f80ae4b42836c05f2661235e39892a2919b1cc491148c783924bda402c067100923161e79316818319b406048bf842a496a45ac3cf240106562108194915f01549a048a180b24d9244fc4212679225e0339392912b106c99a488f80ce4eea446c20f2525222639892a08afb15f424b47438e621d0a110c20f0441087e107821e844b083c112442f883210ba21ac4190869)))) (q (q (ReplayFast.packedGroup 6 0x12a480f51a781da3934232863f1e56440c08a91e1098e469c8e785ed0a02141c254813aa72b18fc0768e4d08ca440c795811500aa364c0178619011247843ca8793098e133426888790f06469c3c6844d0902496c05491cf272717b409d8504a723186c968538b8cea0a420efc1df23194e1e22986af0a82471e30485f90e01114e8e3845323761ae48815381805201549d85375809e07a29b6c1b901094d762b0855b0b4505b60b68224a69704ac881534581da06fc726525b8c324d123eec53f1e95114e0768e4d220604ac22944cf8c564d1a229d103238e03b472687dd231a016c267845308be3b048b380290f6a3e9492d87950f2649dc08292cb2172098c83d829b043e0c649a4c267226d496e3da8fa501da393476080291ce1133e8e387dd231a190c0768e4d00b6440c26791670c56496c85c82c5109e091c8d387eb08ae4d1c04480291d81496e2679167238e1f748c6864301da393402d826320f64d24016925b234d4d2631593471d82440c0768e4d20f600b4044879524ee0a6c968821f0c46099c8e5913706323e9402691eaa68f01240ca44cfa38e1f748c6864301da393402d91031b2600bc8f080890996133c26287950f2621e493b81050f064b2c22690b904c641ec31292d1268b4ee43c685af0a1a4d06249885d104d4b2e32293468fbb1edc88191c701da393479592cb226e1f74082932304ce42e23eed2cb226e4d040768e4d2206045402a91c70f261e940448085268a3b0404c87dd1f4a3eec8c6864309a6099c9b590b88fbb4d1476080ed1c9a4d248b3845f0fba46329a4d3410c560134136843f20f6120414d80baa68b114c8c680ed1c9a1f763f187dca68303b4726802d04da41ea965c0ed1c9a4b2c99ec02f0056459c3da8fa4a59703b47269103022a471c02a92cb0f2a1e4c93b8105264642e4329826320f64cb68f6927b23954c8e32288a0a4f70c6c93d52cb81da39340448085037a070c8078fa50fc61ed48c6845f22cd4a363f1918c9e9b3d348c650278c8a00a40859026a4f7188c1124a758c4a29d2937c6430052048c92dc4c523c119e623c86788f6f19441a3416d8f6e05b2229c0ed1c9a114c22f804922cd48c63228059022e409e1678fbf81124b3c1234fbb81da39340da8f4d8fc6403a773c0ed1c9a2e9622f931b22cd1f760dc900e88a703b4726846308be48c2076cba5007a3b9c8c6806f012a04e409991a71e563efc5d28ee7231a01bc01e87dd226e025413891bb2206099485c81331e564c5c3f3932d0586042407684529dcf1f7489b8ee70c7e496a773c7dd226e496c5d2803d0fba44dc8818ee7002601b403490b91e564c5c3f292770d86469c09c826b20f63d3422e9167095210f4067853f05263e9401b888c9e9b440c773806d217201a479593170d86469c3f5884d00a611342a48fbb0ae93b9e5d2803d0fba44dc881809504ca04e409990b9234e3cac2308c38974b1f7489b82652172440c5d2900f00c609c48dd864104d641ec7608033053622343eb810526ca3cac0348247057e1b0c8d381371dce02525d2cec10fba44dc881826b04e2099483d91bb2172186c32092d10fae041498b8f2b203e04dc7a68d1523191f76881902724f6469c5d287dd1d8204a4137926f20f60adc807829b0fc64b24525918d0086116c8b3526f82fe440c93d91a70fba3b040948ba5204e0ddc137826920f60adc85c837105360d2c52347dd974a409c1bb803d04d242e413792c9201e0dc41a587dd22ce4cec3da91cb1f4a0d0c18e81b715c51f76813826f20f600ec3128ba504d242e493d91a70fba0ddc881817f06964a9c1b887e524ee08941c4813114392e9693d91a7204e440c137826920f642e49468f2b02663b0415b829b080a4b2c8b384b924de121c5d6838307122e6c5d292db87d64762965d0270f6a4b6a946d27b234e409c3ee9103251a4d9c0ed900f25961f8c315918d22ce4bde22d8c38a5b73b040e78fa4a4f74b6c8e38fbb220649ec85c90270fba141c0848139026e02447608f2b24e2026402f918d09a64daa96dcfbb220649ec85c90270fba1934283866704de04e409b861520f63b0479592d12547017c44d9364a4f709a4813d1bb0e4e472c99d9167204e463422e927aa04f409c85c806d24b149ee81390b92376473c93d91a70bda1c9c8e5933b22ce4a8c881850702723b0401a850109021e34421878525a2098483d5027a376409c8e7927b234e17b439391cb2676459c9519103027204dc7608f2b006a4c5c3f288790cca1e342408500a04f46ec8e7927b1f6e469a3eec7dd237618f431f91c70a6a46323eed0270c961f72968c03305361efa965d1030d764ae48e352b580720c641124f4d80ce01ac88180950016009c020803d20f63b0414d87bf1e9a1f5a953c06306960922229c453201d4a8e30c861722ce4cec8e5529387b24872946c4c70fb949ee36191029f7f13247df526f89c2459c10d91031d820adc25c829b090e2b0a92dc27123754936033864b268d492e25491a6a463469c8b3862b0329409e13490b8a047010415b50218c4a1efc91c93b8a03f1b0c8d3418183021dd280ec3d5081a406e1d882b8800f1ea40034fbf8866471a3eec45523191ede3db87dc9f7b01a404a4fbb8bda473a7dbc5ed0a0d1b3e01d93b9044a146c36744bf8ee610243b444b98972) (ReplayFast.packedGroup 6 0x364c04581b50cce4c6c30a85f922ce1abc225833a8117114c0028b71231a026c2f08545031619340768e4d01161e4c082833b0d5e17e433346178bc216342a284530316026c32680ed1c9a070c8d3808a8bc3114c0028b71231a026c3268ee68b1b41ec229809b0c5a4ae22a2c09b01da4cf4726440380e247921d2c53703d10cee0c5800508a60afc16e90b9059b192c12341bd85ba0e3408383f726b106469688121258d062e04d80ed1c9a015c02d8f4c8137114c0768e4d0136014c02b805900b6403c85c918d0cb24a4204dc00508a6026c5b8918c82a30544186409b81da393404d802f0056459c7d291eb20f6062c29f833302ed062e8f5907b237644dc39391cb067615140bb409b81da39348dd84650c7e106c8f5907b000a114c91e87950f2604143c187b9089a06f4166809b261e42e403982dd04be0e3489b83490e4e472c002818b03b23bb40c88fa5028a065a0c5c915020e2a9404b818a871b01cc77741978a821f8204dc2bf23d641ec0768e4d2376119491e87930f0618fc1668105089a06f43cc88210f720014229809b217201cc777825f0692440c89b8727080a472c1c68637061e473c0cb81d9020e040c005809d0142050c11d82b90bda1d241ea8772832f3bb40c88fa5028a012c2a0817a813746ec31f80ed1c9a119491e87930f061134166854b020a06f496c85cd0f2e1f5420d800501ae114c3518d930422412c1f28351031e06343ba84770506440c095819708ee026c3cf886d0b1a0e9426d85e108060832166c005237618fc0768e4d08ca48f43c98783089a15248078105059a42e4825834900e24a147d29103039e06b4760900f000a01c400d901f1f5d0b36002807101da39348dd8465247a1e4c082863f0f0611340de84531dde0b741668fa50c2e006c0cc81068c2f47ac83d80ed1c9a46ec232800500e2084c0e78ec1008e02744938024859b47ac83d91bb04be44dc39391cb08a6001416e865906764e1a0dec54923d641ec0768e4d251a06f480782cd04be185a166d0b920960d2494282cc837b03b472681bd030e44dc825825f21714a36002807300e242e48078187209548f60768e4d269602228f5c00501da086c8f5807304ed47ae8dd91eb231a48f476080ed1c9a016c2329103249700b409092c7272148f6076821b23760014229809d220609dc16e8101203f04d480f51eb88a62dc40024f4b823e0002795c2d50ffe1e8a5d2c5d50ec92dc603a8432904f011c0a1475f8a462dc230bc1c5226d0b369a28fa483bf21e402c8211005e18643bd93b90f1a11dc2d784db02931e2c4134005800a03b47268f2b00aa0b348b3802f174a02243c9810503be42e49468617000a03b47268f2b00aa0b348b3802f174a02243ca927710f205240ef90b90be2192c320918d237609b483d910325a23b0402286cf002a49c230bc00501da39347958055059a459c0178ba501121e4c08281df2172185c1a483710492412c91e46178ebe3d2c30b91e30bba185a7a5d13703be42e4807834b01da39340de875f1e56078c9af475f88a61d7c8e746178292053c00280ed1c9a3cac02a82cd22ce00bc5d280890f261e0c0ef90b9034e06ac03c8549231a192c22640059e5603b4726811308a603b472682cd22ce11ac8dd864d08be463422885490fc6403c0ef90b91e56015430b87930f5a1ee40dc81db2666001407482c32205185e166916701da393422f918d08d646ec3f1900f005e3cac02a936c859b05240ef90b901da393479580551b26185c76087b50a7e46ec8f5907b005a0b24996808908da492c7a542c98c3600b432080550f2a1e4c93b8105111a0894457930f04920bfc1e382c9059a4b7641187ef054d47ae0a4804d0a7e18e40f44617a69246ec0a4804d23d6472c30b81df217219040768e4d1e560154229853f03d217dc2fc863920f64ec43f292dd048d4ec60768e4d005249dc112830f02ed4dd630193c0a6931ed40a4528da6ca440a91ec641231a1f8c8dd51ff8f261ee4082879504224a9c1a581470be6090c8ff8eec9f770c6410f4149a2063e940768e4d029244dc0e181df217200ac7958055022a0b0c7dd808523761e4c082936504860d2c807864b251905260a48fa4974b4cb4795414981da39347958113174a46ec0ef90b90c8203b47268377005608447958055269202243c981050f724c3c12482cd02924ec48c6414b8c724dd20a4c02b00aa02243c987830f2a106c8f0844d09a203843bd8147029605241ac923d0aa54ec622980ed1c9a195c4458451201e15240a381b526654d260768e4d005601542298465231a195c4458451201e15240a381b5010a1e4c3dc93329f77077c85c80ed1c9a00ac795805508a6045498b87eb08ae021404481b508ca403c8c6865711152e960768e4d0056077c85c8f2b00aa114c32693491f7646343259103022a4d943f58457174a02229a4c0ed1c9a09b483d802b1e5601548818115275a472c31492b908a54cb607681131c99077e0ef91bb265a4d229d6c623063e02143ec8224a65b03b472681c503be46ec88193ad20f63cac229865926591b3e31286cea75f176c8f153ad83be098c8dd532d81da3934016811500aa02148d3c79524ee4cb20efc4530cb2469c0ef53a590f6153a9cac0490879469e0768e4d22064e548b391a7005a00a483d8ec10f76)) (q (ReplayFast.packedGroup 6 0x120e69684231ada019c32584211abe00d464183b90766117430c875f283649e442693b90f1a31ac96c844d0b5e120c28685cd0f66219426d80d705860b7c05c8972a837019c32581cd03921fac98b82470d86336c15f8d7901fb04dc07e475f8842357c2118d6d08ba19846968067006a327c13d812106660cd40448cf11b1e1e5443c875ea82f072c0e68215004a505c65f941b1a36097c1318d511b061c946ca875b1b21506e14d9419a836360c2108d5f0c4a00d42118d6d04d2327c22f9418a837108c6b684211abe11744be54178b2a168421084bd282e0a744c0941d282a16542d08421097a0a744c08659075a506aa0ec29d084219641d6859509161afc6ae941b8d0226448f68758a833016c0c854178842505c14f89810916344413186bf1ab9505e6578263282b1afc65e5413839607344b989710049504614e8caea81f042491952ad8b860f6c956540d8ce6168aa05c217042a0b7aa04c19b03420092a03c56d0a1e15daa02c25504ed500e2108425096950062d493d88ddf1bbc37a8612a7ff0fd42ed81a303cd4ff630185f70e014fee26b82a98f1621fa0f1c3f5033e078a152c2a9073a0a9280fc20311e138de8a68e3708be45ca709c45b08d2384a493c927203d4fe62d886eb0e86398490253f78cde11fa9fac09102814fce37391cca7b716d41d293daa7e30f0417493f0a51b0eac1d3824f25190b9e2ec876485c70b9c1d882e2a7e30a0415353ef8a1a20929f6c3fb0ecd4fae1e082f5080d4fa62df85d50ed617ba8c6c5bf231923162d5883885d70a0417588c4a7cf1bac19253e18a2e05629e7c69d23994f361eb8756a7970bb4140868501720a9a96ed00303b63c9292ad3cf119d3a1e74381cf1ec948b61f892258eda104230bc2d50c2e136a8c6c7710ead2dce2da874096c30a0496e4aad86c601dc92a4927955a2dcc5b0918d03da249a8d3c3d30821249e5608923124e15f43b785d5162e16e4341888311a2234c3f9885d0f8e469c2f78b0f09c213fc58680b927b1469e1e685bd0b762c3458880b90f324f745738ad507a6200a8b3cc21110d410e35184968f371dbc3cd47cd81ce1f323f7c8230fde0a8a5bac50123512dce0f6916696c307b48d347d18fa22002191d22d06452d5e9ed922503ad2d3624985830bc52ab68218b6127c22dd45b9839316ae0ddc1ca8aad279a2d325b9d04316c210543b793cb16e54f961d583a707520934170875b06d94f8e46887f327b94f868218b6127bf0f5c1f8876d08254f7614082ed054d4f6e34385b50e8522262da8888a7b311d424953d78dca1caa9eac5d30bdd4f4e31787010c121a6a8c6d04323194f462ea8768a79f21cc29448298f0220a29e6c5b91e9946368c68b6107aa4f346c98b72a79b46349e5c1ff15594f261c9840ca78f0bfc1be91eaa787234c43584f50bc54cb62df83dd0baa1dac1fb87570eca1d9c345932ca783030c05e8024a77f0c0c1a053bb8c6207a2908d2110e7d4ed619288778f1e21da8c6c1f12319178637285b10e56178439f53b1880e47dc3a053898b3a12ea9c3c54509194d7e27f934b818e050a9a4c47509194d163b58754a31b46340f68afea67b173c0c7870f24054ce617f91eb879647aa3e6c3e70b9e063c38781dd06b2205c3e6533389ce4752996c65502f94a462898158a51b03d416f47c98f9221da91ec5d101ce07728f5c325101e233c39f51e584520cfa8e7c3d51005472e23a84daa37701cc01242998bf60a626dbc12b1b6d469e0f78a20a31b07b47d7916783e62c528b2c069020d44de469886b0bc5440e06382b8a17316c441c507b866e1a8280fd01f208707f40f88aaca03f2bfc0f68b60a01f0f5c401474987f21d227e3c65b08a13ebe1ea8d928f9f17440c784450f9e07727d2c6010ccd3d3617f83cb0dce20e40b18eeda45a0c92773d1dd10713b0615c80a50cee11fa726c345076a0ad26fbc40d07620ad26e8c0a903ad364e1f8876f082524562d886e50e7d21b6372888690434d4432a93c08b1b02e42c6480387da104a3f0c5310b451f1622285568f47061c1ac479f85fe208a2c6c42b0f3216342484799878e16bc05c877d82d6075a3a4c0f725311b3e249858d03ad185e401886c8bc32104467458d90ba1f122a2c82d11a511de467845390821cba225c47f0b450e96468885d09250d4e159835185161a5a19dc04d20e90a66304869683c3093416f41bd8d0e3b0a0c5c07924d501960c581bd00ce01946e841bd831637dc0318dd88317015c02c805b1f8d03b631292d0813718a431591648117015408a8084800b114c002809b16e24634076864b2172099c881808b037903b622585e10b1a1514229800516e246340c5809b01ae03b47268d9303c2403c8818191037a099c85c9339041e106c3ca879324ee04143c187bf20964b642268299052a0d4c1a8818d0f461dec23b877c837b00140768e4d031617842a2844b0b1a440c0c88ec1013a086c229827300e606f20f0d1030117114c0028b71231a185c3c9810506761e5493b887901163e940a78071089617842c685450316026c0768e4d1b220644760809d008a041c0f083a50d9e459a1d2c0450c56410c1d246178bc2440c2a2818b01da393409580888897114c04d864d2711022e229800516e2463404d8617226e099c85c864b0bc2062c32680ed1c9a) (q (ReplayFast.packedGroup 6 0x503c65486bf197a1934a13845f263632daa13c027022a1afc65e805b01121e543c99277020a509c1318cb10c964d92a13ccaf0c3e509aa07c027281e32ec2319424a84f50443df8caea84b016c0e681c9020e0b74658864b2845503ea07805b004e50a415f82dd1962192c12394250fd632dc22b804d010a06fc655400381ba120c0138003284e016ca1686bf19b250a415f82dd1a56192c12394230fca117c93b8d5d0446013c68c542d80b6106c090802701321afca168d5d009e013468c8cef041e088c3eb87df0eea115c0ae8084a85b048422f81d4a84f10cc35f8d6aa84301643209422a83311b45b88d6a9afb1f7c22b8f4a9337050c526400382420a7c06e8483004e0eb41dc82b90b4216541db94190436083c30f92d10fae1f7c22b91ef133612ec001841b00b60644042845f08c6356c6be804d068a33b418f8b9b015e05743ba40038b42165425d91ef0c3e4b443ef84570fb61ea43eb820f0c9a048414f807f004e0eb41dc82b900060214a10813d16e250b2a10c027149a239c2449421015e01343ba815d19d9000e001805501761224a13499ba832187c96887df08ae03742418027039a0724938942f03224e0402d805919aa266c693542fa3de1934a16845f0b2a19342d0931b097a359c2f68500a85b16541d687590c3e4b443ef9279053e009c1dc82b91ae216842ca931b097a3564245843517871b945e1542799ae2dc46b4541981ba0a7c24183ad07720ae40e581cd28324a0c025822f04da47bc6b1c5950b4212f41d6859f0eb2151c6b18b9b17862ef4375816b19e9358e2458d4b1ac633a418e86811741506614f83ad07720ae42ca91ef0eb2347ca0c864d00fe16842ca9427263612f2a13cbc326361b9c3728051173605c45de54198c9a122c98d8d10a82f07340e4899b85ba041a0eac48b03a92536291831f173903761dc83b301ba0b9424183ad057207340e4894d282e1ad44cd4807a4ee201a4cdc5a10b2a3304650829f008612f46b0848b012629324a6c3b90766037417082e50906009c4a6899b0c3e1afc35a8d851982194c3db8d6f00b6064422f931b1ac1505e08480fe93371ad468e40dd89060eb41dc82b9129a1ad406e4989a85204ea4c2c057036a4e7207ec1cd039203f206ed4111a3a187c660802704461f6c3ef87a908ae49e406e8043009a3284679897f8b42166c2ca859f039a07240df808b12f7041c93e40dd9982009c2d08595039212f46b0848b17222ce43c6843501ba328401f8cf302ca2b0a06ec5a10b3616542cf812108be11ac05d8d6f1b0a03743db927c929b120c02586b51982073c679448383960734241897f04264a0ca0b8025129a25ec14f942e92f716542d084bd07720ecc65f8d8d12f60b8469682c50172266a4bdc2630d72360a4a6c3ad07720ae44bf81cd0396084c01285fd04760ecc0e4897b129925fe24183ad07720ae40e583b3039a509c4c4941112fe26141708215004a5064a16942f8d6a3302a16c48b285d5066a088cbf2832346a4c2d41103960734a09942d130a363468d82c51a5a0854a0c8024930b504c0e681c9020e072c0e6942b042a00942108984a85f108435a8d60a85b504c0e681c919820b1c0838ca8a82350b4a088cbe9313509c24183ad07720ae42d081cb076616540e684bd0842009410a82e1285250aca09942d131232faa16c29b053e346aa15d42b058e0b0c697542b8b42166c2ca859f199a0b1493e5429839a0724083542789060eb41dc82b90b42072c1d98595039a07246a08cb31a86343ca1382a1097a1084012821505c23484a0982cf1297041c6674483875a0ee415c85a1039616540e681c90906350465994171a1e0a84a1384bd0842009410a86071296348493482231a761f5c3258067020a091c15f81071306039c66754279a1e0a840e581cd12fe122c69c8421004a17fc21f5417996635042d081cb0b2a07341099283004a12f469c8423091634ec4ee845d08be34fc1378c92a58734941618cd2931332c46548caf05860a74a09448389060eb41dc82b9282e072c0e68989053a0a7c6578213004a4b0c3608cbaa5870a7c2118cb9039a072c14e8caf250632dc65892c3284b019c3259361190e00bc22f9422a587182c30283b907664b0aa11c1cd0392041c91982bf02123efaa05d2cf011126261d683b90572120ca0585950b4212f44c4897e92f747640f8897a9313072c1d68595039a2624012868113221d5c3b6876b12f608144c64989875a1654340898f0eae1db43b58979040a26224bfc1cb039a25fc4c08024a84350842448485196d508665d848b1ab5507e0e581cd03925076a0d8025129a07b4489541b8392252c0f68910930b07244c28981129a039c669848b1951502e1d683b9057207340e58421004a17fca0b85a10b2a10fc25d81cd03961084012860d0c0e4a0c1d9897304ee4d84a0586aea6c304dc91949738c0e17fc3334483875a0ee415c94170396073465f8d2d0906009410985ff0c0e346c9348d6d12e61f9493b93910cce360a4b9c1cd0392192c033897289070eb41dc82b9282e34b465f86a3039a072421084231abe35b401a864b00ce120c68d829b0c4a1efc9b087d6890734b42118d6d00ce192c2108d5f006a17f40e681c90476120c6c1826f193e048422f80890f264d860828973a6ca1d7e123936119b5) (ReplayFast.packedGroup 6 0x509e22f84331ad5212e319884b12993676055818109060ee41d682b3284e1e0465e8633109610cc6b58121005250dc6c4864700b6072c0e480890f261e0c44a8d9d1a0a15240d454378eb6362aa19c2bf10120bea3c0c64d0f01509e0c080ab12fe3272a10cd9b194925fe326937e909707340e592830866212c95c8c9c9097212c22f92b91ad5212e95c8d5c830302ac1dc81cb075a07344a6897f0302212c94182b31a65212e21986ed08d61194a1946ed9932117464b4181815625fc336894d09060ee40e583ad076e167c0e69371084218c494182b30302321c6478c9b053600cc9c8846102521f6c64c87a90cae2dc49868c89027a159406e88e50902184c21d869f0dda1b7a0c0c3ad077207340e5894d26e24a0c159897f09060724236846526f632ec42581931ad2083c14d939116e24c343eb87df027a335c2b3845711ce28bc04c80551a0606040455371a6e211ac2368d5aa6e3326c2338c9692ff25fc4a684831b3211b4a134d9f933633b24bfc94d090602aca1b8d9f08d611944bf8caf196e32e40168631094e0cec21d9265195614f49b88ca9198601549d681b5284125fe1dc83b3005250d493282e50d7234746b09391094e0cec3ef8cf308ae25faa1bc94d090636640e681cb2506120c23586b91ac149961dc83b3039a07240839265068d50d635c8d6ea86710cc6ac4d338c6234caa18d25904ed50be29e843aa85b0afca1454278d7235eaa10cf4b19594dee097812119754dc608a81211951367e65086b90905366635c8ca09093026408784d3109134ce253808e8cbb197432c86551a6519766cc865d1a5d367602d844c9aaf1d6c6ab4d9b8eb6329a6cbcd9b1b2e36743ad8d9e9b3718bc6cd8d9926e236826cdc62f0da64dec6cd8d35282319b43bf540f8392243c0f88920a72f1f9412453939a7235f469e53018c021a6a7a5c1cb0392159c0d44e8d84660aca738c45d129937ae0e581cd0c1e4c026bec6311a6f129c21f4483890634fc332894c9a1f121c22d89dc8907120c4a58780977b12dc34d494b839607349cb475f87720ecc0e681c90c9a194c17081068907120c69c8cb307720ecc3c0864d0ca619446a18d2105c234ec4a5875f1925252e03381cd0392117c813894a8f3b08ac34d4781a6fe02aa241c0ab0c4e010c026866719ce324c1dc83b3039a072431d864d0ca619443278d431a420b8469d8d4700b2207c67e84830a924cac1a4904b0fd6213422784d31295120e0e581c9035102ae24180031a8232cc3ce8d39009e01346738043004e35f469f8d0f04461f7c22b820f192637ac69b8d3b0836016c2328bbd0112057405587809a6f222c1a38d369bd734fc649859b076637ac2328d3b0866196c3b44deb9a1e324c0e581c9177a06d4a0281a719f935f60278d0f1a8232cc11187df08ae1f5c082804d19ce010c6498027039235f498d8d3b0ca6193c6908d472096207c1a4932b19f935f63f187b71a6f33f4667810b13352f0e3ec8084977b35f4111479d800632cc6a084830c3a122c5de82a11a1e0104649802717861e3441d8843020a1e740258ce70082324c0e581c91e9606d40e18cfd1a6e4cac0d4825f0692159c690904b1a752f0e235845f1ce234fa5dec5950b4210a425e8003196635042458483075a0ee415c8bbd0082012c6498ce7178634dc0e18ac2978709b469f846b17692ef62ca85a1085212f40018cb31a82122c2418027075a0ee415c8d0f0ebe01447468deb02e20cdc5de875917863512746cc931a1e122c30e82230fbe09f493c878d08be39c69388d3a9bd7122c30e81770a3610d4421878504451d7e01f81cf19cd000e2418003197e1d7c6b18c9e9b2b04a42438a4c9ac700fc0e78cf0929b0724493475f8006120c4a68d5f197e009c6b18d1b00961d7c6c1846b1b2a37ac35c8d8c9bd750a416e94211a5936560018483129a357c0138cbf0b2a168425e8d631a36012c3af8d8308d601fc66d93810f2a21e46358d79272636523afcd5f0ebe117c9388d6c8ebf357c6b18d1b19e237ac3c98105281e3a346b68e71039a072432588a10ebd3a36746800504c609b469692e11aa1503e02c8e7184c634b26f5c12113360224683805b0fc635b26b1c12101da1f7c22b8d631b0649c46b6805b08be02226b1c0ed0fbe115c090846b2702022435c8cdb00b23634a1482dd1a59253665f8027009e010c02694111a36327c6788121129a266c6838d631b0622343eb81051ce23d2c042846500b235b46f58d2c9ce3072c0e481c3265606a46a883490ace0d8c6b6904b1a59358e013899b1a0e1f8c6b6805b1ce1266e02b81b50109253665f879524ee1efc10f93910c460c3c6c18d8f0a7a4ff498d40dd8132043c05d4003875a0ee415c848301ba000c4a6829f0b4216546b1940f0976326c24481291335503e00183ad07720ae424180dd129a0a7c2d08595281e10a424584bd03922ce41d683b303e607c45e08bad282b17b4209540f875a0ee415c848301ba000c6b1894d192e01348f7c1cf1915358e4a68043007e358c0e78ce89ac7010c01f8041053e073c24585950b4212f41d683b708662ed4675845d19de19348f6834504e2358a4a6cc870086010401f94110d7e32f48f78cab195e32dc1d68595076e167c66183450a8e2532001c003282a000ca0792711971503e00180dd0906))))) (q (q (q (ReplayFast.packedGroup 6 0x120c0c080af000e021c313815d08c61aec95c8d6e82bb120c0578181000e021c0ae8160843f131466041618156189c24186bb257233020aec483030202bc0038087015616841dc83ad0b2a00a40b0821b0dc60acc0ae84b71ab24f149378d6082bb05740b083ad0772086c1598bb508420eb41dc821b0566120c057937b0396073410f80250286239210fc3ad0772086c1598483005202bc9bd8007009a10e45258bb7027a10bc675816502d600043ec821e885f00a40e681c900b649bc0c880890be21e5493b821f020e508c0b58ce519e609347774161890602bc0c08007010e02ac2d0859b0b2a167c0b093210c4e49bc4ed416182ba00a424180af26f602ac0c08007010e16840e58595039a4a0c25b816104c609b46938d4d00b202243ca87930f2e1e9c082880901ba4b2c2174161815e00a4241937b00b63d5402d85a1015e16540e681cb250612dc0ae802909064dec0c08007010e02ac0b0808924de1e543cb87a710120374217c2630426072c0e6842f0cda19349e286af045608a415f8025135a0e1c17d416180520582217c5a10772166c1d985950b3e07340e482e112f5058602d826304da348c835864b284633420aec15d0f2604143ca8483053602bc9bd80ab0302001c043862702c210bc937879d13b74ae468e479da4de21e414980290b42072c2cd85950b3e073494184b7278a35843c685f123c2131c93e942304c634ba217c29b052616840e58595039a344c94184b7278a35bc96582631a4d058624180af0302001c0b0808682bb120c14d80af0302001c043815d02c3016c02c8d2704c6344a0aec483005202bc9bd8088810f16840e58595039a32f464e8d771ad600a49bd84630836016c0ae8087053634641099283096e35744ed89dd015a00940258cef25ae21e43bd8161085d021e65e8c9d1aee35ac9bd815d00b6118c01485a1039616540e6879d1a32084c94184b71aba2ed44ee8025009608cc6778c1d02c605ac04392c5085d1e760ae805b08c600a40e681c924de02240c88d850f2a17c43d380dd19b2508c08382dd1a55057602d84630052072c0e684871aba4a0c68c81910be2139c8f04007815e060424192711aee001c35d8d84800f120c057818124e232746bb8cbd039a072c211815d042a009401380ab0b42165400384b71aba1b8c68c866d0c661e72371c4690dc5001e055866d030249c465e81cd0396108c0ae8215004a02bc24183b9075a18c494182b31a32083c14d869b009a33bc64e937b197a009c240843916e204f466c8a5111ce015404c80dd02c2001a967c6bb1941419e04492cf259529d60268cec838733b40e18d4e8f03016483392ca82bb49c40ae46e381da48e453a415d815e060424181cb039a32f464e8d771a56505c02c81210052121c23480890f2a1e4c43c81050f1a17c44508247285a3362057c18109061e043718cbd1b0a3274057815d24b234ac02c92cb0fca49dc934894b009a012c6ae80ed1a31057605781810dc632742418cbd02421e046c283b903960eb41d981cd24ca0b9466c82c702ba4a0c1598d19053604ec521415d890606043718c9d015e1e049328cbd19b236146778d5d02ba4964695415d8832026402a802904224b2c3f2877b1a2a051c68240af83021b8c64e8483197a1e0405583b903960eb41d981cd1ad605741708215015e35ac64e8d5d08be2532a14c1cb00960ccc0b9415d83021b8c64e87811b0a32f4241943b042a05746ae845f109250a466c415d890632f405583b903960eb40e680af884218c494184a7004a0acc026942f19de346414d820f00b6106c0908029075a0edc6c383450c460c7c9d692d1173605743eb80af0ee950ee3c081810dc636143218c9d00b6120c65e81210052072c0e68d2b058a091c3f584570112117ca0bcd5d250609da371c0ab07720eb431386e30566199c115894aa82b193c3b4536b996234bc693884919992e2e1709428931300a40178cb68dc702ac2418b8b0dc604ac3c080ab0c4e0ee41d9898926ee0b82959c3ad076610324c4d2b313120eb41d994150a0d4acea148483027647c68f882ef05da2922929d2530d3147c652182f514b13e96312819097b3189c7d2869a9717189c253869b0c024c6a371c7811942321c24183b907661b8c64882e10c8a50a46448099021e017c9b584d324e23262371c4830f0202ac3138c87282e1a7434c8669039a072c306860b004a1b8c64b8b8b039a072c05586270d32183430580250c12098c0288ca723e205c437e4b8b890200d4a1482631912323c04c810f053618949688777a56602ea371cc9719420ee41d98bd90dc6322417282c717151b8e24087b71932190c1338263192a328c310803508320eb41db8c8f067e083c14d831b25a22e843eb87df0eee49e437184349717328c1d683b704c6099c6478c95067e0a6c18d8b8a97b3325c651862119420ee41d683b30b2a0edc2cf8c9105c20b14a148c8900be50ec025826d1916151c1a08bd9192950ee6488c8f25a250e644d92caa82f325ca0b826d192a329c3a28ca326fe193c3918ca497b3148c18e8bd8a82f32849bf8c8f0c76194c3288c9119320b1403380ed1097226c12347818f02212a6cec02d005232ba425c0ab1b3a34cc0c08483197a32746ae80291096346407686250fbe115ca1381912702016466c94171a55) (ReplayFast.packedGroup 6 0x32a44d68119132926b600380870392249c4cf80fd195202ac10f8483075a0ecc049894b0e2249a466087a719720b1c13884d3196a10342028bea933f02ac0038087043e0ee41d989ad05ca0b84932899e935b02ac0038087043e0ee41d9936108660b7c4cfc2690f4d2656003808709060eb41d980fd195226541618cb104ca267620691f0932b0724476ca3103da28623d3ccb7197a117465c4161800e058404380930a0505860e581cd02c210b62fe85ff0049058605580070772072c1d681cd085a009430587a704de05823d3c1cd039610b4012860b01561a6c0e681cb085a0094211894b0156001c043821f09060ee41d683b3056609843d389951ab2349447682e11ac203f4162899d19a51e9e1dc83b30f4e108c6b58d2b07720ecc1708d8501fa0b1466c899d89a6267a4cac42307720ecc4ca82e101fa50ac4cb845d286926564a588ed87720ecc3d3d36105be1c42216c0ab07720eb4109860d02c1087e31880431a6d021e0038087042a1e742168cbb0156087c33685a10b2a12dc1dc81cb075a073413082b30f4e00942fe869a8f4f00fc0e78cec885b16842ca8007010e08543ce84b709060ee40e583ad076e0734216812904d2099413082b311da108c012803f01260cf43d3899508ce17c46748a1702c629124cacd5d1a320a6c6ca48ed8d86357468c8d6b090e00d414d86250f7e116c91c878c8dc711842338d58885b001c043848304d21b8a10fc483085a087c65e875f8d72330210fc483000e021c2168261132a1d7c2d08483000e021c2ca82150f3a12dc21683ad07720984159899524b204a405588ed0126087c52749959af61ae46bb421f843e26542438bb508b6119c6b549959ab213146b048ed8396073401285fd0c161a6a3afc29b0d7634722f8c5f1196d10b60438269000d02be0b393f8810f021c0578796838723b4a0940af810e48cc0438483000e070c1d683b9056610b40578b710a3f16842cd85950b3e32e414d9320815f024ca0f4087885a0ee40e18087000e120c05583b305be1d7c057942b1dc2147c019829b12f64e443ed87df0f5249e44ca8c6b258526563188043087e120406e8cd50086191a4bdccd9058634aa28fcd0d0586332a057c4830ebe0ecc1dc82df085a0eb40e182b3015e181c4b8829b24d2344a057c08709061d7c09483b307720b7c21680070b42072c2ca81cd0f3a12dc057851f004923b60498a428f3b072c0e68421008600923afc3b307720b7c2168087000e120c65c8cb119520474161851f0c8f252c934451f8b42165402184b70126297452f84e314b510b6043800709060ee40e583b3039a191c21682df0a3e32c4654811d098e0b0c4ce8a5f0126009228fc3b3077210b416f85a10c8e0eb40e182b3010e001c24185950f3a23b425b875f090e147c14d8bb48a3f04a4686851f1996192c263809905864eaa476c3b307720b7c3ce81cb039a010c4a580250c1a2654357942a8f3b072c0e6845b0ebe010c4a580250c1a1abca158971133a0a6c939475f9a22334c692829b098e0b0c5c9442d8c8e0eb41dc81c30566021c0038483015610b43af879d129a1184475c45b1ab91e9e54380b914951e760e581cd008600944a683ad076e11849dd8d190a7a14fc14d8d8719de0d1418f89748ebf02ac313875f0ccd1e5e1dc83b3171510b622181cb075a0edc0e68cb1195e1e5c2168043004a1b0c65e87b5267625fc6558cc3068a087c18f89ae8f2f072c0e68797196e18c402180250c1a1a6a3cbc45b109e33049e286e38d8632f2323c3ad0772070c15980ab0b42165421085fd0c162ef22f8c29b1a21070e04381cd03964a0c2d08595096e084c0038041004a02bc24181c9038632dc22d8926885f250c0f68968838707340e58213008200949418d0f04d60eb41d981c9081a352c202895703da503a057c423039232e46ac848712ba07b44954087800e072c0e680af1ad2108c043815d842601040124087838632ec241923319ae043c04340af9976120c09280af000e072c0e681c32506356c0e4815c838732ec00384830772072c1d681cd03920acc0c9829b0303024ca0e416185661a6a0aec26f1aee117449340afa466021e6948cbb000e120c1dc81cb075a0ecc0e682df19ae0b0c47688eb004a010415981930536290a003c48307720ecc0e681c9015e001c0ae8c9b1ad24dec0b08d7b010e0b846948107058a04f466b84d314bd021e057815d1936001c6b4805b0c8e120c9bd8cbb0302021c0e581cd042a10bc0c9829b04ce353c0e185f1004a10846ad845f1f4917c602d85f1009a117c6ad41c39a9e33b40e18bc31f7517c614d808903221e5431292771ab63eec53a442f890602bc0c0800704c6021a0aec15d085e191c27385f0843f087c65c4647839607346ce9283131117c621780070be232e42318483015e4dec0ae8481015606040438627075a16548f0863b0c86192c3238cc1196233143369425042a1d6c34b813d11f605f22f8c483030202bc003808702ba121c2f884810156189c24183b903960eb40e686bb09ea35846b3866d278a1a5c159876b042627f493145f1885e00a424180af26f605742408181000e021c05583b903960eb40e6928305664f1435d84f31a3a35bc02d91e10be206420aec15d085f120c9678161890602ac0c080af000e25fc043415d8156)) (q (ReplayFast.packedGroup 6 0x34b4241808905924d8c6c14a758396073410a807b0049212e0ae8d1b1abe189401d84e10b2a168425a85f319b606c465f81cd14ea04245c58c9f08d20154044884b0f2a0a4c43c927701a64ee4112804502d633c25c5c3b9075a073401e8b65856a034a53ac4e10b2a168425a8d5f0be6336c0ae8d1b036232fc4c192eb052600f464f811708d20154425c62500764b1c3df47ad90961efa2f9cd4102ba346c0d88cbf09c20ee40e583ad039a0ad43d68983021204cc64f802d14ea01d45b28025042a34b44a685f316e2341c4fe8d8c96cb05740d88cbf09c20ee41d682b5130604cc64f81c90092357c234892694eb05740d88cbf09c20ee41d682b5130604cc4f5cc9f039235b42318926930716842ca81cd01a2032c02484b48f5b16540e680112806034a0aec94d02ba34b43d680531306327c231846d08d217cc6b68d831abe341c03a87b519b633c408b802b04da266c8ff8d5093071eb40378d6d08c209bc6c147ad836232fc0238213039607349418983004905760e581cd129a1eb464f806d02ba4a0c4c1c4231abe116c6b647ad929a072c0e6846308d235b46af807b250506c64a681b109071eb464f41b18362336c0548069015505760e581cd02b906c60d88c9f090613242638d8d0a6a35b2241c1b1193e13842d08595015212ec241806f1ada260c6af806f1ada07244938f4908c2360a4c1c48708b631a2241c1b1193e13842d08595015212ec0e581cd1306357c24389eb0905260e05483b903960eb40e6879d250627ac15d80b91305120e4f78d63004906c608880d709c216842ca80a909760ee41d6807f0362001c15c813d00f6120c6b641b183621eb6231846d08d235b46c193631abd06c604c811100aa34b40d88d0700524e043c980e9058635020d8cd2d00aa17cc9c087930f0641ac6b687ad020a09241a481b08f5b192422c8d908be7118c2368d6d0fc6360a0d8c7930f06072c0e4906b1ada01e42b381b083130b3c32284c9206903a610887ad020a091c12180e90be606243ba4a4f949e2d940f68b02949f07f40f88ab08907131c2414a4b88c65062523c009020d29160f88b76948307b45204a319a7a35ec9658d28945f16e41e8874093fb06e43c049db9a7e119469d49c5843e01bc669845d19a926b666c846119a9267e11184c9098e35ba4cac91d03da254a4a7c7f31069120e52780b9151d0dae1d9859b0ecd088e2d0859b0b2a167c66b927d098a33520eac1cb26a905860038161191201cc6488071191a0754111826d192a0d2c6438c930906327c14f83ad07720ae41db83b306d603f452380f5171a0bbc2068ba28447001c0b08c8900e6120c64f8c87129e01d464c8c9100e2323464782230fae041482583552841253e64986b51941120e0ea800702c2322403a8073192201c464983b90766253c65082e1058a120c327937e929f25fc0ea48ed8eb605f23d5c0f50d5d07560038161191201cc6488c9301fa321c0ea82c519420afc64e8071191a01d400487ab0d7e327a3d5cc990f5619b444b86af0caa32920eacc8900e6324c64e807500e209ec0ea80f509061ae46cd8ca08f57326423086ed1afa326a241cc8d192232642cd83b3076e167c65283750ada15341aa8be083ab32240398c9100a601d464c864b048e1afc64f87e524ee4e44647863300120754149823b066647ba0eacc8900e6324402980751932192c12387e71012072417d86c31936329c0f882050bda29020b0c00702c2326403c8c8d192601ec64882c30766035c1dc82df03a9070e32b871082c3035c07e81c302c2326c09e87ab098e098c64e8461151105860e18c9309060b1c6508659057e110c20d8c87013203f4003800907720eb41db88ed04be098c64e81610c7235f40f49357057214fc1a0823a82c3110c64b86ed02c123b632c800700ee32346438c9300a600242d083b9075a16541db82b3191e0a6c01988ed1916253c64a827d0f6a325c8f6897f19460cfc64f84bd0636122c5cd494f8396099c0ba8c9d0a3614fc3769021192d23b6019829b041e051c3ba87d727223eec64e826719291eae6438c93191e0a6c1d683b90566035c07e8c9b027a131c5274483800e070c12784828be31bb464e4483800e070c03b8c8d03ab035c07e81c90276076c51841c381ae324c1dc83b319220b7c16180fd039204ec47641618e22075464f40fd800e03f4659811f021a324c0348cce81fb04ac0928119190e01a4654408783da2362003c0ab000e021c24183b9075a0ecc0e4816101fa0acc116822b0d1a084c130826b129637ac30985f1081a070a2f8c0ab000e021c10f83ad077203f4159822b129608b41098deb02c21a34309842304d609bc24183b3081a253c17c89c481fb05840558007010e087c24181cb0766073407e82130c660104130826f0476009421185f123b21eac4a7c1250f4d1eae4e282f312f917c64a583b9076607248ec81c3830204dc27f82df0e2250ac4d181f3129d06060e488e303e223ca07ec161000e120c07e81250386060414d85f1007e073c67145f18392249c241829b0156252c934851f08ba4dfc68c4181839607340e48181039228bc0f68a168387120c09284810156001c043821f1a2217c49b0803307720ecc66980dd0f561f7c9c88d5d04d20b7c69282c3038503f6043800709060724493899f01fa) (q (ReplayFast.packedGroup 6 0x35ac6938001261d1336003805301fa133465e8d2b0052192c7df44cd800e014c07e84cd00024c3c3618d208003001c02980fd0fd6115c044800100522ed2266ccbb1a5200a4a05930e8413292c6bb84651ad1064665e8cad19623314232889680ef01ec0c88077041235aa1dbc8ed0b360ecc1db859f0dbe1d143b2420999aa34ec65c80ab00fa4e043c98105262e349c003851f286901f62368d6908d62ef46ac407781560644319807b000e014c00480fd0412119431f807d00ee1334014808923c21e543c988790f0618f466784d10d723372268c0771992333c35186c309a118f600380770156131c26984d11a12147e336865925811346029889509a2147c6bd8d7f0eb6360228fc009015635f46b08d650eb6359a268c23d003218643c693b90902146c28f825f09a1147e05587271b2d13466a98d571aa9133631f8465015632046548be10f2a1e4c43c878325b2113426684d1098e32ec6be898924b632da03ec465000e0024055807d131200a46598ca9196230e46be8cba80fb01fc003807d0c7e119402980fd039202243c981050f0611342a4851f0c7a333228fc4650c7e001c02980fd01121e4c3c1844d0a9204143ca887907660ee416f807f00fa00240e490590a3e348431ed2232095147e31f846523c2131c055859b07664c5c9b58d290cda1abc086865d0eca1c8469887451afa1a5c69284810c321e32104c00700a6002407e80ab1a7e32f466c802918d202243c981050412341403b8d2b04af192c4504209815634fc66c8cbd000e002463488491b0a03f4029802901121e4c3c18895286e36220c8c07b000e014c07e80ab07720ecc6ce88b701121e5493b82090322093c16f42099ad634ec28f888d1a250646003807f04ee095c07e80531b3a02ac03d88b701121e4c3c18191041222bc31e924b0ebd082638880aa8323001c03f827704ae01dc07e80531b3a02ac03d88b701121e4c3c1879524ee005c69f8d19197a336468280ed0322212444a8d5d0c4636146c482091b0d22de45b80070012276c60e846518d32f7c2318d76983b35ac236846b1ad23564699943497bf119422f8d7d1ab922be66590591a3918f64ed8d3b199e34fc6a1863d01d3134c8f0407b800e01fc03d80e904ed1eb669f846b1a71070e32292cb048e0b3c66740e98766001c03a83b900f60b7c03c805301fa01fc055827b01d2070c5de87ad1a8634e46908ccf1a7e32cc23590268f5b1eb44578cdd0d723362457cbe10f26041442588af26463612425cd2b0d7234ba3d6c0ab177a26243d6884b08d6349467f9429115e33a43f584571335212e3d68989197a3414695897b10951eb666c846b19a503a603f800700f609ec03a807900a6002407e8bdf0f5a03a466c846d19ad03a603f80ab183a11b49b88d03197634a49dd802901320b0c29f80e919da1e4c4cd4c1d997a3414695897b0052212e04c80e90f2650a44cd8cee8f5b01d403c807b00a61eb465e8d0519b234ac4bd884a8f5b014c03d807900ea1b0c66b8d03197634a45f0802901320b0c3d64be180024e045da4bdf800e01d403d80791a42333c69f8cb319fa34f4014846d24624e046a18793020a4cdc6a3875b1a912ef625387ba976f01340ea4bb5837232b25c6c6590e2110b62168d76971707c40f989d696cb07245b2496992ae08144b44b6583de08044ab4b4f89564baa475c133000d17ce16784d317be2d12216c8eb1ad5065697792b682bb072c0e6842c821b195435740ab82ba35e40558009021a357c4a6819519b601d403480711ada327c68384651b06133c31587b526ae32fc0f48cf11b1e17cc014851b028e06d468d816d8c460c7c0b645f38f6a133c1dc83ad076e09b415c8341208106560ca815d1af204346af85f3197e073c67880ab001207520cacb4f021a357c055800902ba35e40488b65099e065431c827696cb02ac04880d702752d3e4a6810d1abe02ac029815d1af201cc03d806d00ee336c6b68c9f1a0e11946c184cf0f6a4d5c65f8cf11b1e00a408581b504c64eb468d484b80524e0404c87ad81d21e4a086c1c9124e043464f845f005e35b4055807519b6350408a80ab00f2341c00c800914ea34b498e800503631924837410d81560024034806d00de01ac66d8d2d1ada192c22e8d8304de341c0ae8d791a5a0ee41d681cd021a32fc09c82b5019504360ed8099021a41b46a040ab836202aa31ac635285d06c60d88d8302ba35e41dc81cb075a07340e487ad0272327c493846b1abe4a0c02484a916c91eb60d88d8302ba35e40e485f31abe1eb401e8c9f08d6249a3d6c1b11b0605746bc884b1ada10cc6c6863d084617cc6af8619039607344a580cb14ea00941a382931a5a084c66d8d1b00be0b3c01d87ac93d7226c3df484b8362360c0e4884b124d17ce02485f2909705746bc846508ba327c6af803d0be712a497542c987720eb40e680cd01a2011c15a41b182ba35e40e49271036235b464f82c90155120e02280ca8593133c6af845f124d06c61dc83ad039a09bc00382b5027200f4065415d8392249c2f98cdb036235b426382c91096057468d83ad076e07242308d8326761ed46c7834519e20c7c5a789af03b61e740358d068363212c0d88cbf00920b240378646859306c465f884b009210842f98cdb02ba346c6418c9f005a045c02a89eb14ea) (ReplayFast.packedGroup 6 0x1f9401d9277111901de0008c9300ee00c2044c94d0002058405591fd192600c403e8c9d26e22d3c03bc00908663662018c001015607240ef803102c247f437689268063077c05581c900ee00c400391fd124e01ee3718d6908ba356a018c07703be036401886c31ad100c60ef807700d207240188cd708c2249a018c1df00ee03641d9806d077201a416f806b00a6070c05581cd039200c409e809101fa04748fe80cb019a02246ad82930902064c30c807a8063106c055845d08c2356c6948d030c621e248fe8211262e14fc65d87e5006233b209ec091146e296a06cc3b300da0ee403482df039234ec69e8ccf08c2131c5fa8b6f0122036454440778386077c03b80ab043e04f42a58007089a0edc69d8e711a710ede035806d076e349c65c8d0104131904104444d80d207244e28926876f01ac036863f0392249c22e87a71a4a082467f41df80ee00040558d3f193a35ac0e181df027a152c0038cbd00da01a40358d2b19b23414111c64b041302640ed906c83bf01dc6b58001193a34fc05583b9076635dc104806d00d2077c4d682df12f60474263809114bd08260e4800723fa10b449341df80da01a46958c3919b1070e004803d000d02260e682af019501ee01d81de80ef02ac31393770156189c95c80ab0c4e00041dc83b305c201ec044800900a601dc034942b0386082404880fd07720eb4521826f0565082607e83ad07660a4c04882711339070e00080ab0c4e01ec044800900a601dc0e681c30526024406541c38156022400480010c4e01ec0298077027a47f40348091041202ac0e680cb055e070a104c5a10b3616542cf8d2f1ac235ec6b792f724f9070ea1583b907660b8411181c3041203a43eb8105259628c408e8ccc8413356c08e8cd28387064c08e8cca827b04e45a74077800202ac0e68161194232448fe92cb192e01dc3f284ab24ee034c14982af191e03a601d86250f7d022600080ab0c4e01ec00391fd011200f41048076811302ac313808880f70ee41d982e1192634ec69083b700f6001c01e80899296199a03dcd3b00ce350c0e4806900d6333c0e18cfd09a60b3c3f58b45109a113c0c28ad880ef326464d8ca1192e324422d884e800302ac000937d015600044bf80ab00f62534044813d01d2147c1628076827b349c22f84631a4a35f46944077815601ec4a680890a3e0ee41d982e101d2000403f8077089a47f43da800701fa014c111813d00e218f43f58457099a00a40158caa8c7b4b2c51884631a4d1336266846319d6266c68044cd9b3e340a111c1c90206297c4cf822309a635a203bc0ab00f62534044851f01d200040e58d7d00ee152c266845f1a4e016496587810fca49dc0df81c519d635349a9817304da35c41878d130c4208922a5c109169e03f2266cd2507720ecc17087810a961e5c03884cc8a9735640e48cd309a607b45a2451f9ade117c2318d611afa35ea268c1b91a0513366928d6113fa33fa03bc02d005e07346be89891a2212ac03b43b78c86192c69740e981d202aa0efc78d24721efa074c07b011234ec4a6845f08c64e4a044c00100fa02aa03dc00101560024003804900f634e44a6845f00fa34ea03dc00100f6194c9bf80aa80f7022403d8009000e003c00880ab0002189c0ef8009000e01246928d2708be009c69787970c86333408a80e8811301ec0048007001e004405580010c4e1334104808903bf19b4326861303be19b40078011075a16541db4089847a009c00487970112335466b884f19b9022602c823d022a02243c981050f064b2c518906b1add082600480070c4e0822266c009000e0124313844d041312ac9bf86010d36030c104444d889a117c2348d68889b35642318d5a841312ac28141df8d2e032434c41d58c4a4ad20c6c16b02ca286a03ec65126fd01ee0049271000301fc0558001129a47f43d6807d08ca11b4235937100f635640c68009008e50c20c6c4230156073453a8b4f01a6349409a8293055e19046698d11114200b444d888c80fb253400080ab23fa1eb403f81cd1aba117c2348d6b1aee108c255818d14ea01f20c6c45f1ad600bc1dc83b3001201140c6942719de36149328cd905ca01540ea80850f021e4c69587b90cbe493c41e888b0a920d249ce8d0483ab06d47a58d048323084c0238024831b042408a923319b101f606982af04ed01ee25584b11ab501de15780d28003001c03b8073000201ec4258d2080f7001c03b8073000202ac03d807d03220634014875f19650636320800700a603f40448793020a4c3c0c682c51a761a948f0418d800e014c32080fd01121e4c08282490f061e541dc83b300e60b8403880d7001201fc05581c91ade3424642841b23c211342e6854b031a040c0a184e11afa077c6b04191800e014c07e8d3f197a34ac6c2802920cd01f60038009116e01f46348d6a80fb119403e400180f6001c00480ab0002253445b8bdf00fa35aa000c0ab0cda001c03b807100e601ec1048001032235ac6958d05112e04346c4419180f601dc104800700a6002407e81910fd6115c0448989005200ac0ea8caa832301ec03b8209000202ac336800700e201cc08681911a4e340499b8d728323001c03b807100e6014c07e8191005202243c98783099a1b0c6948d03112e35fa266ccfd112a351a000c00700e201cc02982bf099a)))) (q (q (ReplayFast.packedGroup 6 0x354463e8c2e9aa31b9c6a84d3f87260e541864a3782aa0eea0c1c183146d344635e90f286cf0d941cb415586ce0552680cd111a7e3062091c1232535331695f8da7024a381a650c20113a5048e97a812286bb002c65040ff8016002407f412382464a6a16dc1c91989048e97883f106ba0f5c0e4936f01aa17743c0884703ce048c68383bb1ab605560aa8d0082470b6c0914d018db60c321aed29b1aa6355434182f707e2356c6808d5885b70d741b283bb05b64cc2091c35d06ca0eec09193308efb0f242d9877c9ab70e548d34d5983f62bba680c6e71a01355e46488829aab07ec5654d5383f62cca6a8c6e5185534068858cff22090a5e1e3829706360c44680473d8d061cf26a7c2cf211534fe1ff8d3e9a9b0efc19246418c8219143634d4b878a1d026a4c6230f7d351e7768d4294eb166453a473d8dce1cf26a1c3cb0e8535061f5839308210c5e3f887a1062e0a8a4cfc99f18ee1a145e8499f8d02267a1dbc3dd076d34fe688838b15dd34f61ee83ba9a7711e40864d398b82141c25d4d37856619b43198696995f0ff40e4921f195e1d5a699c01b002a0402697c37b06b132be3458cae9a5b17042d184a10a8d31f63748c7c8f3f0f943cf46dd8dba145c186430b86160db2695c24d07e648aa393d1a10e4e46ca694c01b001a0332693c6eb0b62059c8f54d2586f60c82691c3eb279134861e587f49a3b084c10a82748f8705ac3e14d1b8456032415b4d19807a0332689c3d52791342620d8d089a230e1c1c48b08998b487c6624c8787ee321a687c16b0dd20c92686c6a509b5342603392950599166e0f083b50b35341e16d81229a0b0e4c20a4d03804e1bfa680c82b11aa1cf267fc62f24a52dbe5b788d085af0c241dd42d385ae0e841694cf38c5a0ada678c16b27cd1f0e3e1832499df16e48f5484d8d562132153c3c1054d33b6004817499d70d04025833e819f004c00480ce99d3007c00880ca99cb0f6c37b85c30eb133761fc841299b70d944274c938b8212f42ce8546970f2e1c5a78c92970f2d3c61a457b8af6154a0c1c18703062e1a66cc6090c021c7a11cc2390685335e10b821505c1335698a873c99a317643b44ccfa18a40ac1508e7e999b18cc34c4ccb833e06640124cc98b824a02650c0090201048e050938a82173284091810b022e3a12662c5c5082e1a2465748a1914202523d1c70f0f45330e28b85a2998301e40d6484986062122414c2910775090601f8174847f090411f8828997f1734923886909b6161c2a9436f86060dba296c5b302ca14b265ec6a50af132ee1f791e2997317749044cb78c9a505265ac287056932ce034806d05bd32c61da832f056932be9b780d50bba19546404cad8022008c0ba4cab87b21bd434887529953117471548a180d62282652c8d50e85328e0f3807123c523b647682b2824736c472c81231df932866d88da50222381a64fc06b034d32761da82b2993300f404a4c978cca1b2a196c32d0775325603581ac99270e0c5844c9187de4762647c03f0685266e1fd899a86df068c1b74c8da7fe2cba52fc5dd07fa297a645c3b5068932261e2873e990f1c743b44c858d5a4a5a4cdc6ad0d56266a641c6650e5d3206904817c98d71c1c4274c698cca1b32621c5910b3a12f261cc21913393076245910e97eb0a2c1dd4be18d060a041514bdf87fa035c3bc4bbd888a135a182c1cb060a47ea4edc0fb13b515c62b48570816b22242a280b4903b207446a4bb5a3c602744754b738df60d0a5b7c0b310ba13a25a7c38b07022bea05ac5b50d0e02d25a2c66d056929d623d88ea94bf22fc039877894b717dc9db4a4b808a05d2521c3bb05161aba51bcb2f031e2ada518c3b507560cfa4edc0f9004927160f3920b035926b657d8c43030a2d7236fc3070dbd267e3418bc0933b0c14012499b87b247ec90f83070c25212e38d884a852311e423d829093130f8c1f08be292ff0c1c1dd497b8bf617dc38f47cf8f9e0d124a6c3bb243e0a2c30948ed85120402475c1e723c601c408048b7803606b2457c10d26dd22860349330912f13348fd489581420a42446d36f021a0352442c6a3109f17741fe8768909b1ab4309484b8e2e184a05ac0b509d313a49ec4679851619e2424c3f5077520f62ce84b48feb1a045b947cf876a0aea3dcc82d0fe91eb61f387ce8313017c0c4442d87de104a06cc62301b101ee03d842c815f0f2c057479781ea4fd2376c4e5280100ae015899a81fb03f4376479587b247923c9c1551d911e3602f9364859b019c166478380f23d2a04dc62701351e061eb922c8ebf01ac97f46e388464c7232fc3ef253119761e291f88c8f0724442463d87ae4632027c04f208118661fd86ad04a248aa129c25300d209da2cdc24d260506be2ea81ae8a971dcc06a453787620e9c15a451f85de3a520f0c3f303c113361da83a904520ad2256c2e105ca02748dd44ab878a2452226c04d0a6e4eea1dbc695082d077e24f84ad0b45070e12e81e683234fec2a8418180d64a120b0c1cb039a064209ec62f268503f6232846b1ab1036618f822481130024934407da6ae49a203bc06911d500c65b2818080030004018806f0386191a000c001015600c403b807d193901de044894d0002058405591fd192e324c0188423039a4dc42558135191201dc53a80d319220a4c1579317191e) (q (ReplayFast.packedGroup 6 0x13524f8c8630bc5275e10189089383072465c48938bc63b9c44949b78b82151a4d1c3f70bba079c9b783650829250e1f883ba874b139c23a83a4864b250c19289d6931b1a9445e494383fa250a481c5b30dd24812405c1730a8d103e27393d8864b1814305898d06ee240c4d193bd136e0f2420789f513e20e4c4a189c105fe0f94192880b101e204c46787a32426282c509876d0bb235724fac023002205ca4f8c421084e1b8437386e914262724501498d931a1e04509498da77a17f430787370dfa26dc37389031346182c21783ef081a0f544c6869905da1a0c8804903885e211c07b890303f6250a207c94302c626dc4a1842f03fa32444eb438f871e103a1a0c3d306812746357884e939b008c00c8365271927262e18546930f1b9428e495787fa23aa28ec3c5242106f66b38595084a06f42dd84c38b8617043d784c286830c0c1c783408987182c2fe8011003e130c28e81cf13e2034c34f8ec312ae07fc48986871291255e5098687131914762618011003e27c475080d303fe4c8c73344c393ea07fc49541bd9ace16940118011084205d40de8f83130e273428e89f10bd2130c7d7893da63a255c0fe890e89873e642118f8d19f210b44e484c109861ecc43d936f07fa1c1c0f3817f0ad2154c49e89d093e310bc4f8894303fa10b44eb49f1840a07fc2168920930f06f4011801102ea007c4c389f12642244c37289490b8a281c495532183fe3a842e286e514253a864c68011003e27d4503c0d30172399a4f8c4211f06182c2fe85e90b7e16f47cc869f1f4e121437289f6930f10847c1860b0bfa24dc0ff8a030bd216fc2de8f990d3e27c42428fa6837b182c2fe8011003e4cdc0e78ea10a4624dc4c381ff140616fc2de869f140e27c406981bc9d43073c0088421003e3a8406985bd0b8a4c840ff9335126d4cde4e6816526862484102933712854d0e216842f266f16fc99ac6e51291273649b81fd03da27342168962a64702e44895321940605944a14d67a41210846b384231aea072430285fd124e11743338d8a927b07f449e531d83e207b449049dd93ba182c2fe8425084e27a434b86810156168a96bc5bf084a109c96b530f8b7e4992975c01900224bac00348b190be22c2981c0ab241127264e481fd12614b5e0e492d693031a043418980a6030fbc9d74e83a1be40bc1508e82900f0a6c40380eca5ef08040f888e2a5e30a7407452e9853a492a96cc40505f54b5e2eb85a2885f3d5421752a78c8a4a9a403c80705f54b3e44d9390844f00ec11352c792121a0c47452c587f2478a961c5bd28054b062f585a2a57f0a6c92552b7913649ea95ac6050bfa199a654c46b1951322e1ec82291916483a952c5b9270e28ba94ac8ad0d8949f611482b69a73109469c88fb24fa23f2941c6e5208149f637285cb208149ce2f585e7241149be1e887f493df13bc27a89eea4cb1754904525b8a4610d26acc0390c4a356421a4ec98bee4c02738cec91ce1490e1e786830b561d0241fc7a9107e10d25c5c61f248525a65c58968a0b316fc82c525992121a0447b4a41a5e236645208a2aa4ab4a6c6b78a2b03fa2a0a684c2111a11092e10886d106aa17d43f6824aa4a707ac57a838115fd485e6bc9217249f07b40fe8b6aa497192c3c6889b01d141661eb9058a4870a743df5239802611fa918c5e926b948b61b181c2a4471a143418a92a3ff193432c8276a3f317048f8d3350a8d47be0f38926a3d7175c1f781e6844f18941134a4387b247ec52140dd8f1a03743d487e6a3cb00ec83751e18636454a8ddc19322560c7c7b751a78e921aba8c6c5c109792a1e93c8434844f089c21a44fd89f213f45434ced802a33b285cc03b24f641be91c8434a0d70f4c6f58410a0cf0f5c3a950598ee21d523e7c3d904521f3a820c5b90bc6490c443503587ae1dc42094c8998423222461c8811185409e3288450a0431a3c37987589f7f42e437592549d933b24235846521993eee5b8926483bb0f9c0ee40d9806e0362216c3d508593e961dc80010cf60eb415c4cd7805a064a256ccd709590af603882bc9eab07cc0ff890e9e9707fc554411d8bbe04726d1c0130012034a08ecb8b040a255a087c10b022a043c08e8da6825304bc0948da29ddf004c00480ca9d93434422f90dc9ce33824701845d1c0939661ed87589c9b1c8c8774deb875e0e9c19f4db182a605d26cfc2131b3d36967c781cf1d5d361e1838d86909307244244d9f842e0ad26cec67b0001366e14e829b1d6136660f985df25e207fc50a4cb187b232c2662c3db0dde1d62093ccc5257e049c0988da49b2f171425a4d7f842635fa6cac0c5004936462ff860d0d3d363e0d581589b1b1be419f4d878de24ba23f0c5ab0b522a4a29cc5390fc1361642783fd08b2079a4a6c3d91299307660e91269b070ebc0ac4d7f842a09ca6bec3d91c9935ee39887b29af307cc10281ff155535ce318843a86170fdc38b830a9ae3001c2d141d38606074a6b7c5df040a4a6c0ff8a1e9adb180c28c499da43e26741dd4d6980de05026b2c3811439358e1c18a72916f004c45b4d61879e4f6a0eec5cf031e0772634c4f318d10b6e1fe82da8af715ec41c4d5f967e07b45654cef8b864a943aa49ad8dce33ba0c1c18313593576357929e9ab348e40ea4d5587e2356a6a9c6ad0e3d354631b86fc98fb) (ReplayFast.packedGroup 6 0x424e6c6550eae19b40be49c980ea49aa4e0c3fd241526762de84ff0bdd266e0e9871e880719bc04f847e80230044201494d802225324cbc011198926460088c38930300444ce497d802233ba4b7c01119952136008884c92d300444ed49638022266a425c011109512b600884ac92bb0044a08494980225022377c0110ddd24f600893c0926f004499642bd80220af2498c01125c91dfe008877e8afb00442be417d802205f2309c0110c2500960088024925749a4300847e92430f8c3ff8835080d244e8fa8aff03f629e2487c0430879242648486830d022e6a484cc270d0a2e8247ec68316bd23ee2e38d5e91ef1ba411248f382723262474c01105720ad404e926291c70fc466848dd87a202e45ab47a79e8e064a381c011017e3652307cf351b7e06cc6ea460b802218cca084161802205840034605801a4ca2185c011061621322fec7232349171e0f981ff154510be439885a88430a1c17243258bb6007a00cc5d50ec500460088019064900462178011084224f2217d2730022072449e426387ee1d9a00cc5c70023004400c83d507e21034131884f0bba27340f3426384c610ba2b8c3d103ad130e2ee8422896b3bfc6a7910889670fb491544238eda4a7a210c01101a900661318325003207fc48989310842098c1928f55096615da210c3250b9616b42708423084112ce2e189c0884f1e4c1dd44258dce4102211d137248510860ff89488033109400c89c1124d0066212897d0846108413183250022163c25985c513c2399c4f484ef124e1a0c8d183ef00321a944cb4425884a4ad425a8a02884b108c73384230842098c19281331eaa4c042ba4421884a108425b8427097112d613184f90649108e131832513de4ad430585fd0d3612d400891a30846466225ad2b5096a19ec00886bf25f112d6008919b0d6a43a2211c6b921d50e3e150829b21d5098e0088496837b11842368e1c81fb16c428681671f7d01ee3728ebe80630f4c1c740239c5215c471a401f81ee4b1200cc0f723c5004600c84e10c16181401193e900624b0c00881c91382469c93985bb195a007c0fd84f71255007e92c88fd11ba05947d3401189c24fa4018807b24e649942dd8cad09c24b0c9f4801112de258c4ae890f02ca1a047d34011927a138496193e90bfa0044307801f03da252449589370d023ebc37280d3122602e437d8ebe80f718142fe84230842199c03d89268063182c2fe867b0d2e16f4000926480470c9421780fd11c500660118019006212d40de89690c0a17f421184210baa130c33389270e0616f42f4826322ea453c22e91988e07004400f87a70bde032c27f80d2898716fc98783ad0ead06f64e084b50062008c30586050022007c0de91a70b764b5c2de85e9019a32b438141bd87fa17740f389c10392109426181bc896b00c400c80230eba12d42f583250b8f08140ff8920896b270490480ab096a098c3b58968896b27042128421096a17b44b440318046182c2fe8699084e270434d801912d24c3c9f484ff006115c622e8e46884f182c2fe8d670d35006600c8577084e008c47485c70c1617542b848e98c16181480786ae8f4f182c2fe8699084a108490484bd04c602aa381c2630be33ac40e78f908b8f182c2fe86990b7a17a413191a8884f109c011860b0bfa1db434c80190eba1dbc2e38ce91a720c922e3c60b0bfa1a642e382632605109e07e876f085d006600c875b0ede1db421380fd085d109e011860b0bfa1a6419286a319d223cc1318005084e080c47444278b5a275c92183cf11a2234c45e88ad10d60bdc36285e311ee1c842c180b91ac1098e4c089910d0a27da00cc2630032109c2e18d9d2799006613180230c1618142fe84230032004421086990e0633a447988e3064a16ec4ee9265012a199c3d380ab0be2047c96348f3884a10848c648e383fe3572381c5fd0c0a03f438185bb0b82199c493850113911c0e131860b0ae3181490486af075a200a131c5d5064a17747aa41bd8ae24dba08ecd3f0775008e0de860b0c0a32e401140fd8c16181465c402381fa098c192860b0c0a1abc1fd811d050e008c30783d5077634fc2064263839210ba07ec1bd0c16181421180190842175435783fb050e1d2438185ed0bd213fc93283ad000e000409c81350cf60b7c3ab82b513ba098c07e8d8a8e0718142fe84230842199c493807b24e627220dec60b0c0a1abc008801f11c6033447d88f3121233e4471860b0bfa2d9434b86050d5e007c00880cd0c1e175493992650bd216ec9498703037a46ca67cc8e325d52d9630586050d5e238c00f8011019a23ec4798cf916ca4c3a67cc60b0c0a1abc471801f0022033447d88f31213080c19248fb850e0fec30585fd0046183c1ea92eb05720eec34b8d3f1d4123ce47981fd11b9238e77388fb11c623cc10292f7064a16f44e048e387aa364c19285cb240a242494188e319f223f2902c76d076d3b9e10183250b7a49941d68d9316c92726211842122ae45f422e91a0884f109421084270f5e14e44e44ea187ae4892733c60b0bfa10942108ce9096e12e46b3c5c50d31238e0f988e29abb080c46e4d39840634e44844cf98b82270265cc6af142703dc4234a0b878a1fd2471c20311c513f627a84fc9407108c2108a031c6e1174503c4651c3d280e2118421227e32a48b949f5888a))) (q (ReplayFast.packedGroup 6 0x24441ff833d0e7e0d2c9ff890a8e7f0f6434f890a867b1cfc18a8911067a23be2ff800f0042184437e81730ade04a44b5431592220ffc30385ff0c2208640fe82011216251446c81c927fe0c941cb891b122e211c1fe83e1129a0c5406b892d119623ba488c73f12161a7c0fe8923070e24641ec891104021014200884711b2035c07b8917125a232e14086a51196220a491c1fd1272242c1fe860d0c0e005c010820112a2211c46c81ad01ee241448b9251125a0d948d386a5223e1114491490b83fa07c4485496b870a3dda39fc1fd12890cfe6ce8d9e867b16e41e182170432084c1ec833f067a1b840ad873f11a61f1c6e882b292a307f40f8890b127f175c0f349338b621b9464449058c1a181c3a489d091df07f448848e593a6081449f482b85fe349a34fc1c90d3d1d0e16782c7210d1a7e1fe921e870b0e146ae8932870b05940b189b086ff15a42ba434b86fe26944dd838512350c5618a897105ea264a18ac2ed05de25e210ac215062a27747e6431586aa0d2c8424215a1920d2c7ea41d18d4612d416382c51df100761f8801c80f714bc9c7401d80f6085c10c83d707761654000867b0eb2181c8f6807b001e007400b821704320f5c1dd800701a636cc10a821304ee00041eb85950cf61d6400b80070b4204e499d8d9680f717fc308807b03a225cc3a1831507a6102c37e882b0d3e33447d581631a5d1a7e67781290d061a7c2dd81fb03da24144b5865f0bae04dc2f743158e8625cc03d821704320eec1ca82130bfe184437e882b002e072401083150726069c67788e5053a338c0d98cfa91cb339c0d98cfc8e87085c10c874307a6506c1dd474392e6074403d85ff042a003c10b80170c2208643a183bb000e36cc37e813305be504c67c8d451a620b0c66f482b801e00840b94743881617fc30886fd19f2442c35f827123811a7e0ff8a0e852b0a54150829f206d0a5673a829d1d15074603d81d10d3e0f4c2ff800f0042184410992e30dfa0a5467c8cef0e863d4c14e8f6c8e871d0c14e81bf1be51d0e0df8e0e852b084c8859081052a3eaa34fc1d108250c56010800f02e6084c6a28cf51a3e0a5614e8ce883a301ec10b8219052a0eec14a840d0392003c00b802107264b8ca0d81a719c23342094ca050dce04a203dc001243e36fc0e8807b052b102c6bf407b87a62394010800f02e610541bb83bd002e0e4c4bb807b10560a544a28cef123616e43a182ff1192233c409880f19e224cc2b781ad127247ac0c7890a852b18342ff869902c617fc30886fd001e00747d18f671ac20a5414d831480f717fc30886fd0042003c3068017003a23bc4dc8975123207b44a891eb197206b434f80d3135615bc05c807b136125de010800f02e618342ff8213003a263c0f6897712a223bc4ba8cb90d3e034c4d580b91ce5263e10985ff0c221bf4677908092ef17fc30886fd0426058c7a88f4f1ac20a546c848e5882a0ddc1e983bd0bfe184437e839312ee239430685ff0d3247324bbc9b3127e359c50789bd02c616e417f8d4691cb07fc67741d18002487c1e98dbf12e6102c47283770c1a181c2ff800f00420e4c97181d112ea24644d481ed03fe25444d9865f197226bc09981370d3e26ac27180b9234e3aca0e8c5ff0c221bf4000921f077a1834109882b03a225dc677829502c61a7c7a7497784264202415c98f19d225dc2dc82ff0dce351a0e8c60d0bfe003c00e81d119de0c7c7b6829b052a1a7c18ac0d31cc50a560f681ff1ace32e4373896a83a317fc30886fd0002487c1de860d03a21a6488041d18bfe184437e8215042e0a5414d8ec702660b7c7d5831502c6251448d891703a21cc41f2882b194923962ff800f00421844109801d019623bc47292e311b21bf46b081631cca3d4414d8f689a3b4114862829b1d2d25ce4b98d1c9bab3dcc7d1831b1e9d36fe000921f07a617fc30886fd001e007408480cb0c1a1a646df8e89220202c467c4dbf8c1a17fc34c86110dfa049417b8cf91d7d36ce0078017003a032c0034d95842e08641ea8d9f1b3a0eea6b3c9b30dce283a6b0c9050dce23ba6afc3ef07ae487a6aec16b1231274e0ff81fd13a50e860e08db8854f234446a87f3106e0a9c1d084069a9f07f447849a783f6080448e49538212269c10089529a7f284c35780d49a7334e469f8f8508d23de269fc45f08c63dea69ccdc31b82116c6e249a783e207bc478437f86fe0dec1bc891c86ff24641bf89a69a5f1a0c4dc4cf992ea1b9c4c74cef92321b9c4a24ce992ea058c4884cd18d062512502c9b90dd22812094c6e51361048617f8d2e821f139c8e5410b8216043c0948db30242396a52bd223149a1a0452b4ccb89de13d458c495d85ca257416f40cd802600240664cc587de40d20c7c18f06fa1c3c1f391f29973175c4ce4cad87f24a6261cc44509b9255e2ee8956984f0fe44f742e985d23a525d0c3ed23b12e6e4e6876496cb03bc0084b5f8e321c543094b57992a0034964460ba3d6275c32f4421850e108416f921d0c160aca53cc5d50ede0fc43b24a03885612324fbc5d90ec527be2eb92990022079a4f5c76b13d30f6c3aa49e18baa16fc3b289cd0ecd0ab6373838719110926016805913d60922155c2ab055a0eea1a7c05502260714042434b869e0d2c84449dd9faa0d347e149db853e02ea4ebc09d008a) (q (ReplayFast.packedGroup 6 0x5fc2aa887f10aa277c27088b091c3107c20d899691b714942b9487b82c634e2292c87b1376149243ac6e511b914962b7852512c215bc0f689348a4b149443a81ed139625b243ac9cb128d149649285250ba616fc43a84e10bdd1496292892911b6256c0f688e092b726ec43d492990f6174c492899d1252256c4ddd1eb133315a453c49298ba624944ce81ed125124963b7887a91eb16f43cd48b18832106c47c48758b5e21ec20c841f083a18f482c867b0dc210ba292c56f139a272c292887510aa07ec20c841b124a13ec47c45258b6621ec20c841f0a4e14940b286e120b2251a43dc87b002e270c27689c690f7005c43d895513860ff4477935b0ad24dbc3328a0e90f7005c0f6891e8923107c20d887a802f005c24888b1040223d2458c017140a12440f8895b108e1d2406b89ed1332106c20e866509da1a948ea88b109b1005e4dd820103fa251c00b88da93772d7c0f889ba96bf281433283fd11de2d9406a8a0f09da2d7a5b9ccb70ccd283e2ea8419083617b489f8a0f22e52d96502884701ae1a8c4288b5f83fa24ba428c41b083a13b44f084d9248e2142477c84716e223ba507ccb7263526ee4dd8731140a25842dc856f12ca257c20f841d13c217344128850940b07f449249ef8552137a4f0c41908361994276846e93bb031c34a927c93b3114493585f7001210fa4cbc99727492706021890780de0252217c48d085e1492248c1f1092123e6332846e8c131dac9f480d526de195428191a70cda1822248c1fd121a080424089d9138223e44ee8491120d27663a489d90ed603549b78655021a1c4430449d983fa27644ee89468c130354339860907fa4d6c9b785d7039216fca068751241615a4298851893b313cc4ec49dd883210744de49d989ce277a4ebc3b3075a0de24e9c67b24f927461fd837891cf0bbc1e284e70d4a235a248c419083610742df876b11ca035447386a301721a142488857248e2f7c26c437585ba0dd243dc99710f615424e6c1fb1269272e2dc8419083e21b43728e78938b107c20e85cf0f6621ec4d949c19382139c27888f4938327b427b88f8937b1a0495249bb8832107c37285b11cf212aa4dcc3f706f126ce20f841b030a15424d8c3550491269e4d3916108be461a4d3c46b08ca452a4cbc41d083e1eca4bec38107060df457249738b7e1d621c7cd9b071d25be2eb884b03cd1cfe1f883d70b8a1cfa4b5c28d014d25a61fd922a92934a5446842598586017c121400f801e096216bc00f05ad1cfe007873e8eef003c3bb48d9801e236246fc00f11bd181e0078606927b003c4eb4937801e2d7a48ec00f139924160078c2691e3003c4f74379801e0de2305c00f0c1523a600788e88e07003c381430b801e0c2a008c00f0021227e0078996909b003c4be484b801e25ba3cec00f10991bbe00789688d3f003c4254613801e3202308c00f0f39183600789488bff003c37745e1801e24f22bec00f126d0af600782bc89d7003c44f4385801e15f20bec00f02f90c560078612804b003c012421780c64de2109c1cf1cfd082e01b896a810f16ac2e584eb112500863d78572803b1dcc882401789fe4fa2007c00f002e0c5410b801d11e2084c2ff4017801e005c01089a6802f005c30680218c22007200bc385001e27641e88017004217fc48e89b113760e0c9ad8905035a1c1c2b785e11395003e1ff800f010e0ffc4d983ff0c1a0ffc34f83db072e25ca043c08707fe0c5410549b38c1a26c69ad85ff120a0d944b949af8b7615ca4d3c9a711e1003e00785fe93571a0c27785ab1179084e3b582130c1900ce04c803293530f640e9433d87f60cf210cc387078a197495d839f1dd9082e007820a810f021c10c49a5870e14724cac3f91a79264e1168cb4932317143ac498f846626424bcc27b008209d202ec14700ba1dd209ec745027925de18493e092eb17dc21f497185ba2e324b5c14702d9254e04f849d0f7925462d586e7184220e24a6c3890dce11dc39e49458c52189c3a84943887e07a4252c4a5093247a249cc00d001206b2210c5ed0ae90b5e0e5893d1f4909661f9828705be09641ee8421127a072c16b442187ba0fcc1438fa5251210821c7c38f1d0924b62ee89c091bb16dc46e490382d6240a491c03924b5246e2338ca891ff0bb447f491980b24b2a48bc5c52041244631493068cf301d47dd44038946100a18bc68d0cf10a5e1e38316847f0a8414b4211842208fa485cca313891cf61e3873c8f470e0c3d148ff879e2f82477c5dd1b0923961ee8cae91bf17645af876491b317643bbc3d707e21cfe3b68b9b0845181e9ac8b65108d0de63b589e0867f0f7434a91028433003c1bc421787ba0cfc10b82190c0e34f21c2c3ef070907460e88f31058642f2308c3d51b3e19ec00082170432250a019c0330eee1efa303d3df0c0d183648589948c0f181c1fe89948c0f0ff448545ff91ca274c48e43859b2a0072109c60d0c0e34fa043c315010e084a1bcc20511fd084e6a788d8810f0c54109808711bd0d2e1bc82ff1a990c569ef831484173284084820b203d0cf62ea8766862b254c4d382138392357a094c0e70d4a139c78e400f92220c54094856f0bfe003c0108611042605d45b94129867a0c5448883ff0bfe003c01086110dfa05cc1ef88ef0ade0d2c094838519ea487c1fa890a867b) (ReplayFast.packedGroup 6 0x266e2b4935a932f011c976498b808641d24bec26f056d25b60e58cc2831b0634513816314d50236143808c92cf359450f49658716358a4b0c5cb021d0c362fb85fb0bf20c34958495f8c9218944d8495b909e2dc499849558ce6251e051847e9277251c4be893a928f25f44a341a5834a0674012494787160e1c57149418dca308a49dcaf307123032471d31318361b9460b468d8d261a3418a444d896e113425d482b8dca14a2411ce371236281c89f4023934e008a18bd40d062d1c2e00d85170895198e11582b68c8f0c2469e4351812a4b2403481e485970ec465189308583176c1fc91e303ce066c377415f82be3662142c6a30e0e238a0fbca2303ee28e2141c27705660adc313835082d30dec415415f8bb6057c1fc864723c6079c07c819b0c1a080c2ef925503fe28941ea8287174223a41158a1b0cf60acc05480c914461bb442e88d124264f7c516415fa7fe176c6b783d526020fbc65181e723b210340bf819b06ee080c1ea81ff1436287450c93df145a0bfc4d6815f02d21cc41f283c9242623244688813104622b41ac835704fe0a0c14282cb05821c2c47482110cf6198c3634935923e1db407d492f802a00240bc491f89be08040fd8b06923b1dac1db490d8dd21cba431c863021d2406352931091c31a44345831491b71a9408748cd8bda12e245ac3d10b721a045b787f491630e0428f477ba62a22d23bbc6810d062efa07dc0fb09be07ec59840fb89be080407d405d8eea1f5a00bc01700b9092e00b824a8423005c1084775802e1dd22fac0170be913a600b877a81f71ddc26f88b1160e236c27485bd01f62b2417b88cc81f703ec0f78ab481f70a1c1ea83ed0392197c8f580fb084e345a274c8b1163a16d426f8681016628bc468885d09d22c9246dc8b109be1ddc5838add11b616f417888cd892e1dbc3cd86a309c2233497a8ac891b72b7426f8b1d03de2ad432f80d720860e62384c70903510e7635f8d8a87331a0427b82f111ae1b241ce839923cd22c60fd84de8f23189c5b940db8d4a036c9854297a3ba1cc414b8790913b0c1444e81ac910b1a7c427477789be1ddc0fd8b2e8f73172c59247b3879e26aa3bbc20309bd1d864bf899a8e2f1b9423b886c8dbf16c44c346138dce26922acc88323ee4faa26fc4df150207f4514454587ea25bc04e929889bf137c6c983d314da1dbc20a8faf14a60e1454f849714f219541f885d5145207b40b18a3f0dce197c8f58ca325160d944bd8939250a48bc11d9309052a3e8a26fca9d03fe28a2248c5450dd9107e1ee8378883b19540868a430606336220dc66509da475220cd3e909fe182220bc65b082d005e00b81f3083207fc4864419802e07fc10285ad083e10749ad884701ae247c49785cb083624ec20c88650f661cc44a3876d1161106e00b81ff125e172c102891f108e035c9ad817f083612443b689468833005c27788da882f494422c819180ea4cc200bc0171282005c0c88a010b66105c5048419083e07b40b289fb12ce149c26f886e8837173420f841b083a4dbc06a87070d4627bc2ac454f90a2478a0c8c017032228442e1854f13aa1ddc2ee896703da25022a7c01711c1137e2e6841f0836107492388690aa205fc998854f01ae1c1c44284de8a570fdc38b8768892b02e49ee448f8a2a1b7a20bc0170322284420b876d1201105e00b84170bb21d941f889d526de24d21b5c76706d60e9c30985a30cde1d5a20bc569002e1c744df87150e3206445088419083a257c50085b312c21d6c20b8937091e26d41ed8cab0bfe24744c587530b8a0f3433d89f30172125443087f727ba25544d0900f13a9123e2d983c905fe1ba41be816b276a14aa20bc75b002e28042d98191142217e433684170e02419c4ad4417802e1aac4d089fb0cea19b43b081911422106420e83db123a1d4c20b859513e60eec2738cb113160f3405c8685091e1ee49ee4961802e17640c88a110846256a4aac01712a9257e00b8191142217642e7895b93aa25569ad893583e2259a0c8c017032224064ea88e183fa2502119c84f0a1e17744709330832316e43988017046628244a089c512ce27ec2e68191092316e439884908467005c11989fa8a57106420f816b0a5508ce2ec83f1002e25040f681fb12ce2404651801f27fe4d6c4d089bf03360e0c2dc801704663d344da4233908e03bc01280d7002e106c20e86a50466232492384d909da279a119c3d10b72005c48a88870e82220c50086e10cf6262c0b882331af924a60b18389240d24963b98122923b1d6c48e460787fa181a470cb710ad90dbe1fe871d06dd236e20d841d0b96135a458c56926dd21fe27785e290a303cc077802483c703cc0f145cf8b861dda292c5dd0e7d06460bf935a802f005c42889c7002e214429289cf1386107c20d841d0b9a13b448f85cf12aa4d6c423817f01ae06422e7c525002e21444e785cf138626cc43f885513c2271a428c8db0b76149420f841b083a175424b838514f21dbc35187070bde138442888e11162174449284d5141a21942dc8d7a91c324ec4a385cf0b721cc447048b18ede16ec2ea85ef10a20e1429289ff0e6227e42dc89c490a3125c35185251162278c4b2865f01ae21444fc48b189c229e438384970d4622c4492c41f083610742e684d50552153a458ca790e0e257c20f841b23d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe1c74a8835115a092c594411d823a0d4a271c5cd08ea138c4fa4a6b8bb629aa519ca33169e2c7c59386c916660fc42da868107aa10341bb8d2323b22bec5778d210dce234499c885d039e103a5a7ca33163e2b2c34293df166616d405c8b27081e21744688882969b035c2738cbc9467495452e8b1f1612485c56f8b27108e035c1e18a33114e22cc923883711b6147c2e68c8d169d29765099216949b03fc7de46478c8e114220ec3fd01aa4dbc0e48cab12c60aec20e4a3395be4ccc3328b1494231a7c3b44a0f90ba103c58149a985ea0be450b475987ba1a443148758931b36c42d14961a4d20d1c6b446479392237a1f9c28707e6191a4a8cb0502d62b9246fc657267e0b8a45fcaf907022c0a457c8af15a60be450c48af85de0bc450f482d816602e450b47e18e1e25423cac8c511a621ac43f478182c6059461145ff8ff24c42296c42d06a5130e439852c84ab0ff40e483dd06060952259c8eb051226a445b4427830e061451943538bba0ff4651935b108e07241eb84c30f02341c213432586061bdc0b783448613152c3b988ae82df05c40b7884b05d72144998425597ea0e443ca85ff0e36095494342078bc20b5c184808c83ef030c05e884b26b502d60ff80b503ee0bac1928203144502d610381ff09661bb41a980b50bbe49549ef89d486a707fc10386ed096635bc9ef835314591bb61018a248967057c5cd44919606287c05a8b0a86a71244444428f92aa0a3c23f4207840e176c00f81f684bf19bc34d42079af207cc0ff81f7040e0d4c55c420783e607fc1038aa30d0a13d492180b9105a234a103c1f7040e07cc0ff81f715622ae43408a2f11a2217437680a904bd0d4e1eb876d1005097e68b83d5050e26fc91b83530d2e097c33684b2840f1db410344fd8d022f1a147c28f05c10f3e07880f500490a0e2159348840f0fec2ec93ed0d56237c3b287150d5a0f74470899283f304fc0a0803d01a507de50781f90506057c0fb811d040e2b5c5118b211586036c58c420782be04741038a5d149a1f8454983cf14ae0bb427e898d151d1a1e37393c6892b1a9417687b2884711dc41c428383f2283c17593ff2602035c9ef828303fe2b5c57b8b1916422b0c197c3e511950bae0ff81f3155d07e650781f902be177c520811d05d607fc1018a1885d7057c0ff8b9b05d6275208ec3f10bb2079c0cd930103920f5c3b6878108461d94683871502390bae2d483cf0d0e1d0417588d110ba02e43768a2483f3125450781f927be0a0c0ff8ae115b20cbc55d84918d02124224aca0f27be283c0fc93ff2602035c14181ff1996125457e8b2912c22b3224ac681117e0f3c92188d10fe6125245fcac5117e49ba4b0c3e50b9611d43528a10917f1a944b088c885074c041f885d903ce066c42893ff194622fc1ea8a81012608ac14141f983f21b5e0ff86d683f3283c9ef81ff141e0fc40fc81f315522ae427a926f0d02234c8ec8aa705fe0df44d681cf105907e61f885df13ce1a8c0f98ab909ea28fc68988fa83ef07dc0fc8207155d20b62d4886b105a2d325dfc20314352ea60f98aa69737080c50b49d5840628b2248c0b90921271e144810691b3024c13b47e18b4a23643f04961a48e25823a1c9c70e863bf41628ef48cef19dc23f42398df205c411c49c58452178493e89d513892e366d1813a96df1a043428acc96831a043428b4096cb1a043428ba8846f178447082b9056e0a2c4988237062919de33b83ba938f43b485482c31e391b263b692f48497139c364406380c6092a4adc6c1138d24a62b3895a86730f24494432d86720cb24b7c3f512dd248e14381e08c4318844914b5f872a1a82465c2ed119508fe398823e854f0f04153424b8c92092a0b6c03702d929360af8a4c941f08145074b4583fe2bfa571c3db0bfe1d52507ca0f09de13d46284a9f8d02352a54ec289051611fa3a9c0b914910cbe9378ae085774dbc38a871901aa0ff40e483dd15022394470875305ce170c33a91c717ea0cbc15d46c98d4a1b22540c0c3017a26aa536c165182d1b2634286c894d718340f342e987820ba2529c6e70dca2bb2507c205141d28fe1e782ed11ad28c630681e49453178415c4a0f83fe283a431c5e30d4a218a364c2ed0d91283e5698b030d4a283c6bc4a1185020bb430b4a0f9606172c58084750b52211c06b89f193e2136a1f0c3e107c62f92119c1a30e3a08ca164c00105923e92506c3d51a4527fe4ff86ae936319244d84a099c8240040da8f98896b1afc8d441d183a212d2503cf0d058a3bca502c9310565113e325844e94031c848d949ff85162d124fdc3d525e60ad24fcc89b17150b9e08682e693e717643ad856c932f0a1c1ea899688971d2c345844a859319ec16449ef8dd22e124f6c62719e5163e2c7934c93cf176464349e3822a3c7a4f0c289014d277e65b89a092ef0ae44df8696833b06744bb49a184f626841394997a46e265c15a49d58c5e0d4a4e7c5f71dc91b762cf86dc939b4be44e5c9c723321ae48d149c78d6a1afc8cd435386a60ada4e2c2291462483a4e1c5ab0b522c824dfc2b90c660aca44cd2890d191b7636e83ba86470c8c6a1478f8f1e22624dac0e714f920f62c8883c9337266c9b749b386060e441b649ab8c1a4d6a4d3c71d06e126961d888ea934318b4333495b8aca256a4cac2871329) (ReplayFast.packedGroup 6 0x1e6634e80d1105a3b0a3a0cb2d1652173408782a92405182630485af0f310e6624b8a790d461c1c3a08a2707322b6a3a0c6810dca1d023ccc6090c2629e437286810e0e1d0639d88cf10824f5c1bb84148c2728b40f78ab88c132acc0f78a268a3b240c3e48798883f16fc3b885ee85cf107c0b78a331f5e14745618385092e0fc453c876f0d3a2c8438a856f0d062c6c37291cd0d421bec1e985f910060b9a28ec3850d3a2dbc3b78d930ade0f4c350851d14a647321a9c0b906a5107e0b78a331f5e05bc519858d083d147628e8b168b1b1d2424b8a790ede19549ba89a30e3d14765948acd165a2bc42738b6f0b19107e0b78a330a3a2c745618385092e0fc453c876f16421a8c3838683110616e446788d110e622b4309879b0c1216ec0e7841f1635184e27086c50cca2c32304c38516421e6c2dd834b1635147630487370d3a125c53c876f0d461954309851d16de249c7e38ec30cca463c09c91bd1c9e4c6c22f91688a3b29e4383876f07e21cdc34e879b0b76147440183d30d421d045768b6f27e51d0639b841e8c271cdc34e8b6f0c26249c7e38491231e22a422291dd11062b22309c0b9158918261c2849716622b3459486a316de16dc05c840f10ae491c2718b168a3b14745638adb16de49bc1e893e28a3b29e4383876f07e2107e372869d22ce21b41bb88d308221f1c1e9877d0d4224248e64353911216d41d2434b8a1a20aa011c023124d0a0e25592412405097e0f88aa284970f8c309416f9466092c141825f160218243a48ad716321a941f182ef0bae0724423935b07fa035c07980ef083e2c842dc861315d20f640b78af7070214741a586e50ade2c6a1a5caf707020f6458e8939035a1c3c4c0815712662a742d185bb163505be1f182ef0b72184c57483c3109209fc16a87fb0ffe477441a886d110e147c58d86e106ee05bc9df425f9466092c12f834b0506287c1fe841f161622d4581434b84be28cc12582830b6e1d2456983fd083e2c0c58586a50d020f443a088d1115a124457f42ada5324c1499783b10342066c514425f9466092c1a9828307fa107c382825f06961eb4156856f123d0ab61e287f51192491c473884701ae16d49ad807107fa07242a485cd021e1a8c42787070402286444e82ad14351eb61008a2686971a042da83c50fea234442e840f0152233c40788c911ce1cc437287ad123e4ffc10081cf143228741a582870582286c42cc3d91d191eb623a85d08cbb255442745d18b9a4fba1a9ca3304960a0c3a483fd083e211c9ad80710ba20f1434087f5119e234446a8841115a20dc32e88e715aa19946348491080a1a8c1a9884e8cbb0f1456c82ef07c6147c32e8377117e2bac0cc83d9138917463a483fd083e2b8459483c30d4a139c58b866523aa229c4599247106e138c28f8b3107024ffc57e4283832a1eb41418b010d0216d451788c911a2491c42e88ad1606139c20793490152174449384910d461a9456985ed0679174655585d11602139c23a892708562c1409f856f01ae2ef458347ad8506253c0f88ab111ce114c2ea83c50fea234445688cf10821a044938665092231a43518405252e0d4e383872c85070d4c58082831615124627986650d890a0e2db83dd0b7e2aac2be93e90ed6274457984e10eae2b4c4938b030cf6039c23a86a50ba21eb426d8b0710ca15bc42c828316090d4e58f894f07ba274422982ef06a5114e0f88aa486a715f41a983dd0b7e1dac3ab867b124e1d54370866518d20e0422988aa86a707c4554424b94660d4c4eb824b13ea2afc2488b0093eb182412583c50fea234442e86810b6a20b4207825e93af28cc1a987490496275c5808abf15a61bd43a48ad3108e2d3458149d794660d4c12589d715861d2456b83e3108e2c6406b88ca93af28cc1a9824b14661d244eb8abb11ce2b124ebca330e920f143fa88d110ba1a042da89d715b202e420749d7878a1fd446887f30d0202e49f846098402288a125c24b0c122c2c382c2011459097e1008a2484971d24382824b04be2c2a125c74904be2b3457082f507c62ca4352824b114e1fe442380d72621097e3a4825e86d70dac9ee44918e6e12421a9c9d706a627d455f80b90e6e2dbc2da8883141e23424fac3530e6e2dbc2da8a9f11a221740f88aa30172103c558435386a6275e580894f83e22aba1a9ca3306a62d3c4eb8aa3154a1a149f4876b129e0cf427083db0d462ac44938aa70b6e02e42c6840f1566215c2b7924709c62ad24ebc1f1157e2b4c34293e90ed6253c19e84e107b61a8c581892715ca16dc05c858d081e2c1442b856f248e138c583494f93a2097a1a9c2bf06a61c16590825f8e0a097a37ac2ef05da2afa1b5c94f05d1097e2ea85bf0ed6275c1b5825f0de71d9c3b293750caa04345f0871e86a70d4c5a7836b8baa16fc3b583db255a1d543ab85730dea3b2404780190aba0daa1a9cbdf057e24ec1cb86f30d3a0d4c5b791388de717542df876b13ae27d412fc3a70eaa1d5c9e985390de6097a4fac9d70ed616fc2ea87670eca27d40868be18aba50325efc2bf0e0a2c2c34e8b6f05de44145ef835396160bbc1a98af08e0b0fdc2ea85bf06f21dac4eb8fb9035e21143824bdf87ee2d3c1ed8378969f2c2c58fc1f1157127d62ea85bf13ae1c1608693b30ae65034298875086a71dac5858acd0e0a)) (q (ReplayFast.packedGroup 6 0x490c27c91368af704340f98205168514b617a8aba88374f0c937410d821a081420d841d83fe2b3a20dcc9103fe2b4a148c2ed12010436086841b108e035c14880b5083a15ec3b6852c883b02d42d581ff15d612cc5748ccb10c50a4614885df083a15fe2ba84db908e03bc2ee83fd27fe29ac52f8d1b012608ac3498b7304ed1076086841b0bba1cfc0ff8aeb15e2125455e441b821a105e10281ff15c90f7e3f685f4852304340e9428b84f625e4964425586ba3ef20e9c1ff177d047620b930d109d04361fe8205023a47640e9828b07b24d6c0bf884701ae177c0ff84b316062c1c08686a509de1dcc2d685e304aa2244579870f197d0a2e1fe91d90515074e1fe91d907be07fc259935b02fe211c07780d70bba0ff40e48b03157e2c1c2d686f510061a94277841b1602178c1ed82911122074c65f8d0718d50f7e0ff83fd23b20dbc42380d716062afc57985cb0dea0f9435284ef07bd0a462e283db1946072449c890b052226021efc90107be2002145c5df016a27743b984da846308c46c6411d9ade17741fe81c9023a057c20e411d823a080c0ff8a2d142e1254512410d87fa072406a936f021a1954145876088372c2c20d8abe87bf21ac42f91db0bc50b9e1ef82e68af707fc578451f89de16a443144db818e4dbc06a86550e2a1a3493e44cd8126050a259c5c90f710dbe1c8836e889700f4984441d89664d6a20dc6a50f650fa637f835b808a00fc09d435787de07241ad836508160eec683884e847f0f1c1f4823e85cf07241fe80d526de211c173935a867f1b9c39588b9117621a48ee857a86270fa491e421384263d72188c3e911950a8e38885f7245d08fe14086830e620a8c188823f0ffd0a8e39887ef062633541514297852e20c2186c3a91f650b9e6838a36815b002c523400f815a003c90280ad001e1a5419f8289242e0ff468d8a6b0ae90aee0b88606801f003c17380ad083a0aea173c0ad001e0aec12a83fd0bba08a41ee884726b6328c173927d099a0ad449e85e1153a0d143a3892c85cf211c07785dd04521a2c34887450e9611fc496890b10a20b9c49b809311c247fc42742bba42e1b240564237801205ca007c0ad0d9208dc0078a13249d08de11b835717e2314c00780ad186a493c0e48c1902c60bfc1bd83dd108e4d6c1fe85dd18b603bc23a84e709b6318c54082bb03360c342e1850f0b46112c760430d97e2316c3528397183205dc62f8f750dd24dd418687011eed0c9654e85a2846f003c0568d01064a0d5c5f88c1918a6316c5b586a50bba14ac0b193ff03c64d6c423874118c605fc0cc85cd10a2043c433856b038e01fc1fb83dd045608dc65b940486af07f4007432583da003e0b7800f015a0edc3b68b08801f003c0b783c3015a0ffc1ee8695018e48745938adf170e0c9428f400f82de02b434a80c707fe003c56f83c306ae147c93e8d0086af02b40078adf164e0c9641a88ad08362c52190c96d0e0505362ed8a30816f1c0c3e840ada7be1e8c0e4832516122ec42ee83fd1426211c9ad8ca317e2035c0778c5b05da0a0435280ad07b602dc61a83e526221fec3fe87f90fe221c442088a7029a18345c3821118a6031437b8c5f02ca16cc190867b13221b84294872f0b0e1af42c086168643316c3d68c4c84230f349e5414d87b6035c5f88bb118c606b449c85cd02ae260440188951a0e314c33884790b8a474a05bc3250f4602b462d884701ae284c5f88bb10f924ffc6298c630b9a200a056ca1317e2316c3528bb105020bb41e6935b02fe211c06b8b091832058c40d8c3507ca0dec17f93111e561fec3fe857f0b121ccc39a87c1101a205c0a681d706720c841ab80b7015a188c108481ba7fe15d2401c3cd0d0a02e446d924927b91ffe1768b608f470c949278b088aa70bfc2a946f799ca332424d86f68aa71c3c0c387a3102a206c3d088810b12154a3e4c5c507fa17741ed81c910920a449ad852b0b46068c0cc851919ca245c34487c3062a213c32c89b2864b0c940fe8aca8def171437b8171087247c2192c1fd06491aae2768c38864b07c41928a13156d101e48188770c110c960b783c3241a0c944c4884701ae0bd456f8b270d562bea192c84701de035c9ad85dd0392171417a93ff10962b7c59383e312021ffc41a840706ee1f241ed8303045e21246758325052241c2295d3750a551f4625c84bb087211ec01241dd81ce1a940ee87d126211f361d581e08f930e1c57747c38d121a3c34f47ad8cca13b4366479989e6280a1b5c3c106d51df699e929d03b91ab61d78307876a0c1c4ae46ab85021a9416a87ff106a22c2256c8db24ba348211ac3dd050e0ad490e83fb060a08d425686ad0d56258c2ca889e8e83035c073884716d5136e38785cd07ca1a943e68b6b108e4d6c06b817f09b60d6691d83588c130f24687448f87921df437487c287e71df43e4890284b744142029138801f0fec14383dd001e03d416b83f3251208dc12d86ad12d110461c393ea87330e1c28f42e7926e123a0b7ca3302de0b9c1cc89bb0822288c0f78aae88230e143b786130d024bd43cc43998c120e6458d8385164203ec1f88a790ede1c1c1e889150dca233c8b3887306ee240c20883d315d10e661cc86098b76140c3cd4399870a1dbc304865f23d6035c0bf80fb092e29e435187070e8216d43408399239e) (q (ReplayFast.packedGroup 6 0x10445d982ed192d104600f8c670822319458581ed16da211c9ad83fd150203bc2b48a6b26de17b4266432b98ba230415f8b0b084a007c62784ed18ce10446328665161615bc63085d303924ffc423935b07fa30dc07785690abe0e0c306936f109e17b42f5940d0d56158c8d38c1b08fe19340b291251f1e0cac198803f26961d1a208c01f189e319c20d8b6d0392175c3a48bf3092a315462e84450b9a1a94271886710a648fc208842b18c216ec423935b02fe1f14256c5510e0e142c2f1884e892b007c633841b16da13fc3a48bf30bae313c33283fd11de317422284ed0d4a45cc8bb92b9196e17e48d344938e323212212c1ed16d9106e0f68b0a882f19948ce441189da1fb21e3c62710f90f061fd8ba4877f0e9c80d43758b9a1434222855086b3347414e829f1cd5052623a8149021d0d2e5fc874916ed0a9e5bc834b16f908661c382f50e7a1a0c10c81cf054d0d2e17a83c10b6e139c05c868508ea124c43088370fee10420e9c1d3119d0c8e233892685fb007c1ee800f13a20f742df876b0eae1d5434593fd02fa1c4400c42b9803e10640074285850a2d443728b54850b1b9c4f7424b87f6279c38e8374840b23f459b4123803e048a101c01f124907fe730834a83a7210464141a38d061a045d6410d803e316a05ad21b0869007e3d6801f021a105a043c97f07b208a430c868d1969007e0ff8205021a0c3c0e985df242e4d6c043841b0ffe068c49d884701ae177400f87fd016a0724579877b160616b417f85cb0d4a169c5828cc908e627c20e9c10d1add05e646d8a5882bf054c0bc408783fe057c2d5810d0bbe35bc90b8a130ffa092c581808715fd057e1ac810d821a074c05a8a1304060c1c142810d03a602d410180c702be3e941ea83f1050e0eec17e82b304360ae433d9205142616b41e485a90b921b9c1be832282bf0fc40af4203a7be1eb40e9810d1426080c142c1ff1751080e0e9810d1426171c08681d3142616a43738285124d074e3d681d303fe080c9ef89d5118a234c43585ad0f9228920afc61902bd07ce126830a82bf0a1c1ea92371f4a2262086d3df03fe0f1c0f9810d02be02d425684db166212cc2128b2482bf080c0f9810d078e28b40af80fb07aa1ecc6918a1c83e716a42d683bf118a234c43581f30f921d2a1e3c5f5108e035c2d683c7092a2aec92188d310d61f2456c44958bea211c06b83c707a204342c58495158a172c212c4ef08491256256873124860a0424a85868b1717d442380d7078e2e6c24a86ec878f04345668ae113aa0f1c14082ed095a2cc459493ff0b9613bc352858b15f9161e464879f164a4ffc57c4285a486234445688cf10821a0c2c382850ce117d62e385a903e617d436b46178ca60dc2059c0b3175917fe03581a88b170bfc1f286170b163caa2f1c9550b450f9e3478689126d07761f381dc8b9307cc7a545a983e617fa28fc95109f3058c53644f5a64e49ac272c0750275077617681dc895b1ddc27284ad0b56172444984f9161d139625685ab0b921e52256c41b0b5a211c50980d715c22ca435287c91122491c2e28b16883702d42928a130ffa211c06b8205160616b435287c91122491c2e28b44877f07cc34940b583e602d21acc205161502d60ff80b506b20efc5098ab50b922abc9ef841b15710efe3d18359816a07fc3498359155e2ad42d485c909ea0efc9ef878e877f35e41acc1ff0d2602d40ff851f09664f7c42380d70d5a0d6459883bf095a2c921acd3df0b5a02d40ff84b30ff60d644498b2086b307fc3fd80b5096616b49ef86ad26b605fc42380d707de13941ea840d06ee28344498b2915fa236c17f83e50e1e0d62272c0b503fe12cc27280b91006178c59446ada7be16b405a81ff09661fec356451f908e035c0ff87fd03fe02d43f784b3040a147c58147ff840a2c1a3f7c2051601139605a81ff09661fbc5618ac509ca2b323fec20515a51e3e4498ab88d5b07fc4498ae08d271a4c0868aa6883716b420d45a78b4e1e3c3044691880a445a125c2ef049508d61fd8695060a08d41e7867b0d221ab400091fa8fa317043e840b78b8202da3ccc5af0f311f162e687c48d570e2448645c58b9a1aaa1a5c5b1069508663738218877f02d42e24399877e0e623fdcccb02dd1a5606186948fe307244ca47ef938605ba20ec41d17b51a4e18786928e17072c38547ed888a23e21c7c38f0325161e2e485868e531a0c5bd42858cca13e439482850d8910468eb841080bb00e4107805d03a91f868cc914d09163aba3e4c5cb10fd1f063b990f28f73449c14e90c289cb1394449448f81720bfc1be848e8f670df43f0440785fe0df420347ada77a35bc1878693277a1e8e2ef8a5c8ef707fc2778b028eef284c08647618da6354a3a5c1ff15611d1e2d088288e8319ec00081de8e7f1ddc5e747358a5e077a183c3fb060a0f6406383071f4a0232183c3d9050e031c1468695057226fc1838024851b0a34078847b017e029a183c0f5060d1cce2c89388845f08bc647472ba00244bc0db8f98862b361c18a471592724d6a37bc70722cd1b262ee8cba8d2b0a1c42c407980f20472349c10d277a35e2338c1f303fe2ad22ffc1ff157117d624a8ab08bc70a04176877b248517160ff8b1c8b8704fc8b281428b13031c15b457b905e035c2ff441d883a4ef42bd45878b56) (ReplayFast.packedGroup 6 0x1fec1f288cb01ee0f542068377095a47640f944ad85fe26b40b18670885b313c9378c4686a70bbc1768baa869747ac4cc858c83a7441c36091ac82d304d409b805104da17b420a41498d0a0bb487f40af82d21dbc05781690ade1d244d187ce815f05a43a481d3095a32e42168729015e30045fd8353172902be0578169095a32e4216874903a605bc8f58149069626645fe434b89ce11d40b286e5137a23742158b8e82931d240ec834b1726059443a40af8e92074c2568cb902d210b4394816f0a9202bc0a484d717ad05260e98749095a32e40b4842d0e5205bc057865f01ae173428685490b621cc436784970d4605223e7c497104229e2367cbd509af125c53c8031104112b63b7816883a705a4662874918122b842d981650ede1d240b48cc5180e32e42168bff1732139c23a83cd01721a14367416983a605a43a485d7108e4d6c03c817f112207f45f68beb17de16ec5f3866509da11143e785cd01ae07245f4847509ae219c91f84ad0aad1f3e2eb935b108e0ff40e484ff0f9d22460e9935b00f2211c1fe81690e92175c0e4816f15ba2b6c56c84ff15aa199427684450f9f45cc65b931b23da199c31384b9107a24f469645c58392031c8fc852f03be1f3a255ccb713da199a0e9c16903a607f43a481690ade2fb20e9c7490ade2b6a0b4c5c502d2224c0b483fd0e92175c0e493ff112222545708ad115aa0e0425586e503a522560fe816891271d240fe8adc8b8b15249b9437586ea0aa42e2479983fa05ba0b4c1690a36130e9ff857282d305a4195874917ba2b4c1c187170cca2f9a0b4c16907b61dac3a485bf15a632e43ab875517d22fac33d86e108ea2f9c21587990986216a0b4c74917ba175c0e48bd307fa05a419588918b7e1dac37941698e9205a456946198bc6003c30c46db8db64d42446c5df0d060f1a435d1df145d20ae3b681228e77073c7d347298d061a045c846419fee44940db8f8e89d33e8480481b722650e863078f35074111de5a0872916710c064bd8a7882c3001c0b083b9075a000433d82b513050b4623b873a823f047c758421d8dca178a072c2ff02c63492070c6a506020e8c47f829105da1a0c10e80e101ca0b442748641272d039e41b80e710c90dee2d584e306f61042200c86b10561dec1c386d70606495400786890802485c0e483f509c61dcc4238a13111a152c06b88370c02290c46588629057485c435838b07121aac94d882b001e1dcc9b7871b001e152c0e4832b07ee0c0c0e2935b108e284c52181990e22171c42886830126393a415c38b10552226007877291030f641dd8981131e030c43d487f92b6273435d86c3236d21ee1d48c9c885f031c25c814b0b1102de2d7842e803f13fc05b400f803e003a0b7c01f02dd060e00f818290ef007c63e4871803e267a435c01f170d219600f8ab690c7007c5654861803e29da42fc01f14c1216600f8b9690af007c5a44837803e2b7a41ac01f181520b600f8c769057007c5414829803e31ca40bc01f1521200600f8be28fff007c60747fd803e30f23fdc01f18751fde00f8c348fdf007c62247ed803e2e0a3e4c01f16551f1600f8c5e8f67007c5e647ad803e31ba3d3c01f18c51e8e00f8c7e841b007c1064795803e2d723c7c01f16a51dee00f8b088eef007c633474b803e314a39ec01f18991c7600f8b9e8e33007c61246ed803e29ba36bc01f15dd1ab600f8c2a8d57007c60c4693803e30ba347c01f165d1a3600f8afa8d13007c5994671803e2c5230cc01f14a917d600f8ba68bc7007c5e845df803e2cfa2e5c01f1789172600f8bc08b8f007c5d845b7803e2f222d6c01f18f516ae00f8c408b53007c54b45a7803e28aa2c5c01f1541161e00f8c0489df007c5f844e3803e2c9a26dc01f1701104600f8c28878f007c5c4430b803e31c2129c01f18d908b600f89e4840f007c54541f3803e307a0cec01f17ed03de00f8bb8804f081c695802713da0f1c15b826d03e5009e1038fa5050e483c07b8026831b29c40c640f7924634ac4aa824d0a02140c09b827704561eec1e7819d0bca17a428985390f5e151a013c2071a5610441ea8923049a009c11680f704a62dc43dd830b104510967bd8f8f08ba3e1207bc91301ee249a07cc0f912dd0c2e135830a84a7007c1038d2b08220f54491816f084a03dc20b4027803e081c695841107aa0ef4143920f12460a4c15b887d0c5e1854318816f004e03dc20d892704a6105e00f816f061b07f40f68a4f09ce2d8a129c1fd03da2d2c3738416804f007c126816f04ee094c35182bf24aa0c3407c935b27fe25bc03c802712261e9c3df87db101210940fd81fd150a29ec17d88d6884b07f40fd84f314f506360c68faa833b05dc0ce8572861b03fc04a424b90964852103c923013a34ac4aa824d040e0f5421280f5026a030c2f080f707520c340d2824a861b0eb426d87730eb61d7418681572581136e90b84b38baa26bc2f74425803e248c695820707aa0f6421281fd02dd109600f92ed008a01240b7849516e2140c21284b302c634e448944b3982a298c45a8c12892b02740998d18884b306c43d8c4e883707f419542079a56248c1268287083603d4103441b813a033469492ed1a3223a4115887d0c4e09da208c2871a6e4872195c01f18ce0cac5f9874908362db2195cc4f065622b462e84ed0d4a)))) (q (q (ReplayFast.packedGroup 6 0x3ce07b800f0a9617741fe812101ee284c42380f301de08b43bd800f0612072433986750cda220468d86ab004a29ac90587a70b820b4a090ca13045a0f14115884701ae03bc2dc81fd106e138c352815509c222f407088ef0cf60ff49ad817f04221a3c1ba84450f92438409081488423346c5354155942607f4271822b01ee003c07084ed0f81052650985dd0b82031c0e487110d5e19cc18b852f0979048600780f71426180418440fd8b7202e41d140f787de003c0e485dd14264d6c423835701ee297c1b493ff0a56348c1c9876923b20f5452d877f12e21bf4339822d02421c743d988630dce03f41c481630b6e1ebc7bb41218d060bb400290c50e46440207bc22d01ee04841978a130afe0fbc8ec85f50e3a484c37388cf101e0ce44314121908e03bc9ad85dd07de212c1c9809313be25e207bc3ef23b24d6c108884f02aa1c1c1ab884702fe003c0e48121029221c434e82130d4a03dc87f9307122221fc31b829104ed084e10985ca829307241f7884726b605fc1ab8211109e1c1c8ec815502420f4439880d707aa348c1dd827f057249bc46481490b561e7c20841498d4a052215cc5b907a21cc436788c90b0d0526340926f09ce11d44648579137a491c26c845d01c104868ec80d7001e16b441686930d4a0f240a483d51a460eec0b787ef04fe0f9417f8121102a20643d0878b0b0a236a0a4c00f105a1a740a485e284230fbc8ec8357108e035c509800f0d46296c9ba887d0dfa0ae407b85ad0bc620b4197880327fe17343d140f7801e21c451788d10fe6124410880f70b9512462e4871905da1b9c88040f789ce28fc2bc866501ed0ae61ea83ef0392003c5098a5b10fa0ae4910935b0bba328c3c983bb04fe05bc69191d906ae12442d687ef0f461a4c1f285cd0792154a248c3d10e6217741f78a1307aa07240078a5b10fa0ae4910935b19461e4c42389551a46242c1dd827f0b4a476435183570b0e232446888ad0d9e1a0424880e08d9f1ff43cf87188b0f49bc41c87188af32524517441d807e181a1abc5790cc2284c007883507de476420e83571a4620dc1ea894d10b115e6509800f106a211c077935b0bba0fbc8ec841d0dce0d5c295884b072620dc049827d02c60e246a8804b1eed0d5e509832f10b20fbc1ea840d06ee2004007883505fe26b40b18836865f284c0078357106a2004441832f119e203c3738339106d0d5e116884701ae084c35282ed0af213b4070432f9922211c06b8a1304261ffc197841c84270d5c10985aa86af0fbc1e887311426161c6ab82810f3e476420842138426284c2c34213910623443f9868305260f4417693dd01524ffc271884726b64b6c4d1841106ae1b9c1c490c7251e084a363d0091c8e06d47d046438c8618fc8df466383da07f452786a51685186e14281f511c517160f681fd16c516c607089268b1b3f6c0d98f7089af006c23f44ad8a7e49d2243c56f03d111f65858ae50dd62c12216c3f714210e6e2df8758837b0e6c411891b037910663c18ce0878737046e284671b8d0e968899127090e3a5a1d1c681074a49ba1cfc1f1078d0e6e411839b08d2116c716439b9c42118c8a043538dc641a400c432587720c9219fc59326310c8e8d991c1064645ba053c289017a029c23e897686171dbc42242d98b7e27aa16ac5bf13d107ce0f985c705de2162169c0fd0f890a4609b8846845b206c070800f0b5a13b434483fd0fde08b4509884726b620d406b817f0d4a19941c191d90d260a4464b86c505da19ec2f185750573211c07783fd14d62a04331429182c60f2441a83e50b5a229c45488ab0ff2204c406856b0522048407281c70bc61c1c10d807f07aa213c8ff89fe845b003c116877684f30e8c1cd892105a9094e41b82ed10c509263bb82ef106908b60fe868884570bbc0fe883683e70bb417a84ee83d7441468890fc833b016c04240e181c202bc1a5819d18921a9442380ef01ae175c1fe8ca326b61d2420c8c4f03e608ac2b981eb17560d4c34188831196232446883e50ff21fcc4568c3105a623fc3638199109608f410d8661003e0a8c0498cdb04f107ae070834b033a07cc423822b0ae6312462585cd09fe10646278aff01de175c1fe8ca326b6031c0f584cd109507ae625817f186207ac942870f22ce0cfc37085c5182108ae07081f309fe211c07785d707fa328c9ad819b14d61c0c26641f381c20d2c0ce8419189e02bc62486a5108e03bc06b85d707fa328c9ad8749188e139c23a8a3f175610b446492471a1a173462593ff033629ac52f81f30bc213320f9c22b07fa04d425588d8833b0ae40ce81fd01c202bc1f182ef069607cc9298b170dbe2c420f9c3c3033a07f407080af07c60bbc9ad817f108e035c1a5856f15ea494c5898b0f162e22c438786a50b7220bc41993b1197e210435e872c833b07f407080af07c6211c06b8b0f162e06744658ac0821f1734087419d81c2078c2eb83f503ce06642f0929901de212c0fe816f09fe1332070c0e114260672070c00f01c20c2c0f984ad04a507ce39e81fd0ce103861a4822d0616135c0f986e70796484c46488cf11a21fe42b5880f10821fcc45693ff04a61eb435285cd108e4d6c33880d702fe0e240b1833f064e071c4d6872f0e1a186c1d1839f01c2092416c44d78ce20fd40fe91d90e7912b642380d707de) (ReplayFast.packedGroup 6 0xbf62c2829100950a3601f855482a701ac64a92a10351012e02582fd001e161427f829707ba17b42f287570eaa19ec3458001066a168c29c92af206214640a9828d02dd012e17e800f0b0a13fc14b83dd0ba617b42b787570eaa05bc33d868b00021c2c19a8149051a065c0ba80c300960acc1d8893e85fb003c14b83dd05fa4d12025c04b0a560d6a17ec00f0b0a13fc14b83dd0bda17943ab867b0d16000419a82fd0b450cd6201847f014604ea17ec00f0b0a17b414b83dd0eae14c436a82fd11c20cd42b9855d23fe27da2cbc539255e40c22c5c1391535161e33280e08b0b4fa4007457f8bc228122b5c0a3027d05ae99d854101c24c9c0b545579f4a09bc0498091056624c454e870b0a7215ca2aac1771b620c9490745538d821aec89a410d821a03822a5c01b002a041a295c0c324fe02b2279c4f301c112262448c1c8a4b144c2a3437581c20dd49008d3887cb003c1f24505852e16fc1f244ef9ce20382222c44501c113b60b181651739124674184851cde0a74753448585360a7c82e44838a1e26da086c10d1c263844231910c885725944b3442583be41d2208c3a51d22121474941bd837a03821f2c23510564a6a1e5c82b04690f2621580e0878b155c2c085548787177c3c783890501081e27680e1840e249c07089128777120c69643418a5e20f2103c3410ce207ec2d882068683249c07083bb124e331407d91eb02fe29e4383876f096613841a084970d46197c06b81fb151232fc4648a8d242629941e9803119ba1f3a1a0c927198a05bc58b83c31192484c4438a2f11062b9c370867b15820f4c1a043c3961e249c6628a21077603ec32f80d723d605fc2788a79092e1c1c3518cbe8777249c1dd867103f6038410343bb924e0fbc2ed899923dd0e8e1b4816e87431dbc6aa434187420d041ac43a18b7a47ac1f7860b095a48dc53a84bc871b15742b9437587860dd47bd846d1ef90dd623584691f1d0a3630781bb074105ae146842481e703cc36b816b0f9103ce0b180f2851b0a347c3845b1ef90a36230828c860b07b45b4428d88ce3de20d6c5d507b20ff4171935b051a22dc0d6830511d50da62de84ff0f350d661f785d7039216f43b78cdd0de5021e14383d9010d0d5e36191bc867315bc21e4327a4aa007490b430787f64f4216bc837060e03dc16b430783f6217a16bc1ed10ad093e1f89220846b290492a81c7838e0e540e383d307de10320e3c5a70dda0f240b18389046a162c2dc92130dce233c99c856b101e21049ad8861064e05fc10d872f038e198403f839304f908d62d386ed02c61774292876d0b9e205c0bb85a90a0a139c7cc40a787b21a541fd8307050e08d418283cf05be029c12782d685cb16e41d142d785ae2202171d35b00e2211a170c26905c50b2e5098a5e851f02941dd428d87ea21240f381990595074e46f8440831b1dbc01141698126209a078c28d0f2e1c0c2668024809f00140e986b50d6643c2023c27d26ee09ca011c3ed08260ea43a482d305ca4a3402780230b7a13fc4ce93d5067e165c0d584b702b21c0a011c3ed08260eac20a80470046099409b82de80470fb420983ab05a64a340238169239e013c1d684150e9203c40d5932b034e006c069813b0046099c147814881e30fb402382e508260eac1d484150bd217940c6826701e20b8416f83cf12aa4a444b68572831b0fb420983ab251a05a40278749004505a6933926881e3013c1f682e508260eac20a826702d20b7a023c16f009e0fb420982d3251a0b941d58d5b082a473c3a4818d01e20ce40a180d32656011c1ab826724e20b849e289271a7206cc0df832f1bbe374c14e8dce86af050c0c680f101a6011c3a488d9267e06f4493433987da105420983ab05a6063417283a90e92024c1e783390ade06ac948433987da104c1d484150ae64f849d18a78865f058c0f68b34831b0b7c1328140809f0fb420982d3251a0b941d48749009e063414685bd09fe267401293d50b2e363a0c6c04f05a610fc21e85fb0bee15bc38f8a78809f0b4c1f682e508260eb420a91cf206a1d240058093265601240a1813b09fe05bc34e85e90bca013c2b7852f0c8e168c4aa828f04ce0632027c2d307da024c024814305ca1d2499584ff02de473c81a869d0276356c02788a311b20e3499f818d8d8e249c0c68465037206fc79c4317830a061c5ac42e587da356c0bb85bb08260eb41d58415067a17543cd899d05d2255416f82e504ca254c09d430983da0a1217fc1b91b910ba63d7817684ff09fc38e42d38726348c9f28414857343d435990f6852f16fc007428186b2333a13fc6830d2508b60f6878e845719149cf4213837e06e47a042119b9a06cc6f040b3816202ca0f9d0c303823d8a0c6ce4f0d62394a0aacc99204505262f4856282431a840bb818c821f09c4134908c821b443c88c845f1c2903ce0b286ac81cb0f8c140829705d1007611680f30d0603dc50980e503e6003c2a582a3003903ce07b80e50b8e07f4431401d801e0072072c0f302de07f407280f7001e152c079800f139e284c38840e581ee039405480f30e9608b42da80f707460432072d27d01ee284c277877b01ca1a9408640e5845a03dc35583cb056e086c079874b021e1fdc072880f119e49ba087c22d01ee03cc3a58d211192491c07b884727fe043406b810f0f4d)) (q (ReplayFast.packedGroup 6 0x285c0f78aa281630e14309408d81ee1a340588689011a218c271868f00621a0c06d883726b6219451788c91026063c5d086d681b7077406d8865069608d207bc4e3011a218c058868905a620dc0c180f710ca039c1884183906e138c43180db046902c600783ca811b05bc04692050d110236018808d26b62902046c4e30d1e00744328a0d0d1a060c04686d7242620740c7408d803a21940b780c7014e20dc18987cb23ba274c5174031811a1a3c01884e2811b02340b7836909b902361d18031144a062c0e480b1158a071c0468d16838f197c0b7876f050d02c66628b29110602c46628b290d060f4446887f327ba2b642dc88d30f8e075c17b82a517422bac18a831f0b0e0b420c5c031074628940f78ab0824706ac45b83ef0696175c475403180621dbc2ba403182fe081c22281230356062c103816f22fa15d427f860f00620a9c2c18ead039e3e32091c34b0552048c0e342a98cbe035c24b8a790d461c1c26c82a907890d5e3608356864b1bd41928ad2850f17542de81c907fa32e406a936f0caa34ec2d186d90aba34cc38885190a5e2ed425e408d850e0f5453c808d06c21b6a307d2f50329182e2ae897a8bb70e9c9d345cf88da17261038a248b8f26a450f82f7157d16fe03d93688a3b45548bd845f1c7d0fce04f83f289d738c422d8e3c825f04bc4f144d585ee0be42e3440787821d8419e41d591360752196c40718ad05ee196817a891f0be44714407879231421f9c49d08fd0e062e98cc886ff119c0c9431d863a161c819431d870240bc1f98de5063a0dfc0c9845b205a1ed42c680431e8a15bc08d8fbd0266073c734437f880e0c761f98de506fe0c74138902b09c219842008507001e0074344886b0d060fc491088fa863b0fcc6f2827107e637941c0902f0326116c816933b206e1ed47a2837f20560d0c18e86d686ff0fcc6f28271205607047a2837f03763ec21bfc5770a8240dc391837f20710fce1f98193070240bc22f902d099e39a43da81cf1e89101e2f6903a87e70e04231902e87b700240f4438187021b8c81c438188aa37943f18fb10ca20e04133931b203240b401787b71dbe044c0d84381a67e09ca1b5d3271392050218cc4f30fc107fe0b281fe862b0c6479942a78c0a3bbc3844219a02e47447d69083028e06cc0b640e5817228f40fd8ab281730e0459e831516a21fb410c8b4705da02e43b5876f170a2d9c341838701c902e63f685d507022cf418a899d16f21a1405c8b67070a0a1435093ce81730e0459e868504322d1c18a8b51070e02e41b5421987022cf418a8b510fda0a9c3b5876f170a08645b342a78fda175418a8b5107022cf4011899d054e2d9a1c0c7ed1f5e2d9c0fe8ab2862b0c549de8b66862b1fb418a84ff07022cf405380c726be483c09f8091138d0e061c08b850d060bd42c3886b040e2df21dbc207088a436a18ac381170a2de418a83b716790c561c08b85141623444568681014e2d1c1778314876f2de407e8b7c87031fb41db838116cd0ede3b88d5487030f6c3f6838113a22d1a1c0c04b167a0f6c3f685bf0baa1dac4dc875716b619ec1c0836b017226745bc437980962e143f6867b0d022de427f842e83ff07fc48a431589e6161c36642db8d3e0c5216cc2350ed6101c26e837914f60edc52482d905b627444dc8a3514b229cc0ee8a7c85b30de453d8235080e137416c876b0b7e146c2ea83a707b63ee43a7876514c6471c9fe86a307e6240c27580a910de4fa425e924709c229f423985cd088a13521bcc235080e13741bc83db07ba298c28e8a4886f308d420384dd06f227444dc83fd14b229cc51a89b50ef9101e11a876b13364b4a1f3c1ed02dd0b6611a876b0b7e17543a882d90eaa298c1d383dd0eca2924203891f108a0f9c539848f14f5101e11a85bf0ed61d541ee8a490baa0e9c3b282d914c61d441f98407017229cc3e18a7a8b631b8437486e514c60b642d245ab928a48a2295cf7d039e3a7227dc46108ba454a266c6850e7d068e0d1832a88e30f3c4b540e188e20382237c46f01c111ae23580e088db13ec070446988d20382233c46701c1020604080e088cb1194070446388c60382230c46101c1117e22f80e088bb1174070445b88b60382224c44901c1111e22380e0842711b407040ff8a5603fa108c213042103e607c8cac8897030c266422b8266112a02fc05f045516a62828ae28b4f141444f45a586562a122c6c62b0f110d2e1a5801c85ab0b541f242d985b20f92057c0af0039124e2ec84928b17141472c423f85da08fa2c2c1b303823f6211bc015046d160e30286fe89bb247c1c280fa89b313742c184d88afb02b42a581748aaf24d448f93cd01f5155633b85a28107020c070452d893a3322192c6f50a590ae643f89cd0572273435b86bd21fd0bf6157869a852f0724146d2ef03fa0a260f68a3480970f7414b8585001e17b43aa85e5009604e427f82890a820a32144c3dd052e003c2c284ff009604e42f285ed0eaa1d5c345855702de3e9409b82890a6214e42b7832508fe162c00d81530b0e0cd42c6428987ba0a5c007858509fe012c09c85e50bda1d543ab868b0aae03842b982fd0cca05bc19a828885fb003c2c284ff052e0f742f687570d161794385804b05fa15f464f42898e1605bc2c6858b05120d6e049809100490cd60e081bb1e79) (q (ReplayFast.packedGroup 6 0xb8c1b482d088971b04359841085a30b4410384f30f323142203c79917590b4617183bb0e6e081c279862d0c4e18a41a5840710523ebc168856f09c2112c24484ab9bd64762244c16f02ee1e047d18dd51281112e13883950726050c0a0817702de027411c932b01a5101e10384f3105213843b784b285c7081c279846d151e11b411a83bb040e138431586270c52163c41e84b906e616842038a7d0b9e0b8c0fa8a3a85c70b8c42388ef26b6326449e82a71a5a1b9454a440788da138447a82348777081c23686290776101c11a90591531101e27984070896003c416444b880e0eec10384f30c52416463a44078776081c1b484068777081c23683bb046a101e00785ac8777081c279846d09c218ac31386290bee101c225858f107a0dcc25c85a108f62a6433e858b01963bbc1dd8a69007a49a454a86e9054d112e3138629083a2a4a203c20709e6138431586270c52112c76884068897081c3b5841b165110de1f786c10d6643542348e0a883b1dac7684411a1aa116c870440798ea163c4ce43ef87de116c2318e2287df450c2348e2e87c313fc2e143cd8792455a1e5d00103723902182c1fd06090b461688c750d0a2f1a1e2cdc708c2370a1dbcf85063e45e21d2c3b7074a11a42338e16876f443c70a846b22490e96708821322210e6622f9186870f06e48014385840e293a1b3c45f08d245da1b0c45f1fd90d663b583c086570cac22d84631c510cae71a846922950a9e15391791c7a117c8a94315a3320c4e2348e428623119c2358e38860741a47e3876885ff296c95c42f39c9e463c22f916885b742ec79691c9231e17cc80842d18d061a045dd428f851e168a15dc61f0c4a453a154c19319ae00ec70f42a7854e451c2318e26854f11a427542a583e211da0f1c51f02ee238c7bb401f8bae0fd40f181e70ae6066400f42a387c6156446588be85130e94244841084f317e421b847e8497053c0a94239847206fc0d98dde84730bfc79f423386724942118d17511163fe2101d2ef051102e60f680b884034e54487814283bb0c0c11882da83af117c70d41c78b0e1cb20d6c00f0469064622283c4823b4494887845d223103e623d85c281ef117486f40f383da138a03cc07903220472064c0f701e605bc04685bd0bba0ff4651935b01f21e4465b922716e610dc2b78031019212e464984bd0bda1a9c9428a7526de09341b389a081934d6c42385dd07fa328c2de81c9127a02746968525004a0d0406485ed05cd03e6046816f108e4d6c07b80f30ade00c407c85ed26de0354143836705ba0a2a0c1d0d921ce117c70740f9811a15bc01880f70bba05bc2e788ef108e4d6c07985bd039203e40de84390a5e168c23d824b12760e5c2c3912481f317740b7808d0b7a17bc2b7884726b60ff46518c9911421a9c12a8b57001a10e43e891f919fe030469540f781e602342ee83fd02de13fc1b4893f1a2a328c07b8183083a03e20c1c4ff0bba07240de852f271e050a07cc0f90bba07242c3818281ef16f43c88cb7244e4c6c00f814f0a4903ce0b7808d0b7a17741fe80f719460aec0798791196e4c6c00f91ed0a4903ce046816f01ee13fc07980f90b0e06b207cc0af142605bc19282ef26962c0c10380f8835b03dc04682bb02de0ff449f8d1509fe17740e4818382de4374874845b21a214bc9c78e8681f3211c0998a130b0e43a4192844b0c0e369207bc1c90bba05bc04685bd01ee168c28985110ade0ff429c87af0a5e328c9ad884711de242c07c85ed26de035414383650f3a08e437740f9a3f2060c1b940f782de02342de83fd0b3a11ec07b80f9086e1be4478854682e3390422f917c81f305bc046856f01ee06b423c869908f6255c1fe85dd16e6032c0e480f9120a05c464984a50b9e067e2c38da482e314f4466840681ef11e423d859d0ade16f421c81710a8e1be437889570f3a221438a40f382de00c49ff81c6811b03dc1fe801d046a080c04680f304661a340cf91d90dad067e373921306fa233c420818f8b0e1cba079c0f7003a08d4101808d07fa4ffc34691d90f921b942dc86d701e64f1a0c5c01d0469060e3c88c99037903de594818b145a060c578816f0d1216f427880f7031e2cb435086e9033e1e6c58582f921dd067e2f6899a831f03dc2b7868881ef062c516803116160be407b418b83062bc40b7868907fa13fc1b48a13127e0cac5948ae1070e211c1f1839905de1a9406b883104f220343048b2d0ade2cc403c83b6830705bc34485dd07fa060c0c78b3103ae28b4509893f03162ca4570819f00f2066426186a5003e1e4415184450b0e46020ebc18f00622c2c0c18acd02120bcc07b418f8d1205bc1b7818b145a063c0e3c3d306b1062e57e868903062b341e6816f06d2284c1958b2915c20f84177884711621a942bd41838d1217741fe816f07b2062c1b783591616071c51684ff018e02bc59484ab0305071e344818b06de05bc1ec8359031f0804585418b80622c2c1fe81c902de08a40438ae10e0a05bc34485dd07fa13fc2c48b290f22060e103858705de43a207bc03102de495438285bd0ed64dbc2d580db8b0e43f2058c195006302340b785bd006213843cd40318062036c04684970d46220c46888ad0d06161c3624031811a03dc01891eb016103de1d1808c81b702340b78369011a00c48f5876f0c1e) (ReplayFast.packedGroup 6 0xa9c1548627016a2e2c3eb8105019e1f7c93c845f1f0a188424080cd010605ba067ce1f212244fc48c82cd01964542040c0450c5a08ac0c9815104ce09c431586270c5218543f18081229e387c84891531ef63f8414e8147136206d40b691550a3615942b940818fc6110c022862d0456064c31386290bee020406791a504620c047c840cf8456099c3f180810252011431682710c560aa40c981510c5218545c5829d0fbe115c93c8115010a033421a851b0ae615940978523019d04be7ab8f3b13623e5a066c0bd019a08d2094c05900ae3f2208ac5f70c2a020c08a816f090210d41a38ecd0a4604ba040c0450c5a08ac138819302a2189c3148e391c7a37146ed829d063e148c0a3822702da02f406681fb0469011609480450c5a08ac0c9815104e218ac1548627016a2e2c3eb8105010205ba05ac559229d02060a8826704e208ac31582f7045609c4315815104ce02041b989190662296c15f82470c920d9c28e4045825218b411582710c560aa40c9815104ce189c25c80b5008a053c52540b58902185428d80b506e60e6c3f289190662296c15f82cd22ea44fc8378b8a873721e493b84351716453a05ac6151c3e02d417b404584ce04a413880650c4e18ac41e858f0c5a08ac154819302a215cc2b68045073638e44fc82f687370e6c2ac845f0d6a45dc3ad917c873706e47f04373a122117c84d436792320cc452d875b057e0b348be433186ce454217bce1f1c5637e4072820f859a032e15f8a5a808b18ac31384b90aee0dcc04f81290c5a08ac13882a9032605441338615008a04242178177061e0e5411286f50fae1f7c0828457010a38ac1668df8808b01140a88627019605dc1ca8331132622ba094c271045618ac31387e30252164c29d820f06e615da094c7e30c5a08ac138862b0552064c0a882670bee04a4240902724d21b8c1cd85f70c2a15dc28d83b705ee258411a43b78f7e1f7c93c84351c3e42447f089b122a90e6e2b78cec82531f8c0b78129045609c42688c9a841f05bc29d85770bd60f2a0a8c26704e208ac316862b0c4e18a430a831d02a2433c87790871c0e042c3f18fd121d6433c10786e321e21b44324895f042e19fc1ef43018a4606d410541518c56189c31485f702a2409c93486e30ac20b2452d83010bda141c00784be860318a4313862b02a217dc93482c914b61b8c4fb902685a33b4427585068593409c2b0855b0dc61edc13382490bb6140415683fb0eca1dcc1ca8577046e26da0a8c2710c5605442f6818282a318b418e826704e218ac31386290bf6185428385010306003c00e84810b121dcc1ca83930812102c2ba85770bb2143c28d89b702a208dc164849d0e8e0afc180803b05a10c068698e81054223ea168c31d086a20ec42181050f0a03a4248845f059a37d2164c5c10c56189c66484bd018a0572156c00f13221422124c5ed0dc60f02067c1b51ff9033605e848104ce09c4115862d0c4e140c0c980cf05260b2407487d7020a0e6c06682490252039452d8993004e0f541ec8396825317e42fb8128849317e42fb8e0708be436c094d02724d248e49ae40cd845609c405e80cf073627b424085030bee16ec06692690216120405e85030c5218ac13885f713da033493482a70c5a08ac0c9829301d21f5c08282670c4e039452d899307b2176c5388997091d03960728e2b1bf2493471d40e588be0d9c48c909a819f18b424085030792189c31485f701ca107424584810a06295c06780d109b1042e703845f21b5033e1a39269019e042a072d0eb1c721564813834724d215bc78d80cf022a0e3c52840bd817a09241568627079208ac2fb857b0d0217541c886290c4e162c138822b0c5a18ac168853713da35f40538a5b0ed225ec2b78a8101ca31e4604857d02510b463428681090217dc2fd8bcb16ca15bc266871f08a21c3c28e4249855a0e5431486270b161204115862d0ee6140424091a91b0243cc3408871049214dc44b42ad8c4e08ac13880bd05a20ab4180439f8bee2582180c01d001e12042ac868107ce0f1a168c62d045602f40c98301079209c431586270c5215bc1688559054e1a0434283b702ee0e7a1dbcc2d00962e721cfc3b7063e117c6e242d1817a0ab613885f705a102f6180848104e217dc05e87b7055a0de44f685010c4e02ac2fc83f324610ab61388481017a0e7c3db83010792189c34086850a0215bc5e582ad07ce03921cfc7b70bee012c1bccb8d24d102f63138629073e120418085830d0a1a041e4862d0c4e14042b78bcb0a6e27b406180bd14d60f9c1bc458384e218ac31385710a0113ae00785ed1da10c0627583008af709c44b0855889d718a4313839f883a003a180c30104e208ac3158627073e13ac81385590ae317b41794559a2ea117c71c44eb860212040b784dd8d02106a26ccda708be3a8a261c5ed07750e7e240822b0c4e1dcc5ba801d02121a041cf85a4860315d41c9830089133fe40dc8e3888471b9c21143bb80320f0452d42e3a0c2117c6f842d1868e0502115c4e10c5a18ac313862907760b8c168858f107a12e42c480a9045616e424480ab145e234c3e3857102b634b42bb4489840e1a0c2e5422b8c5a0b8c2fb86270c56081c1dd82d10b121224270822b0d062ebc2fc89610896469c0f88b3a8457138425c896107de08ac4238a4e8913))))) (q (q (q (ReplayFast.packedGroup 6 0x116973926d097900e60a880530232020c01c87e30bee49a4313804500a601640a8826704e218b431486151bf63f2c85b9025005e0c047ac8237061e022c11240838c52189c31682710072016402287e3019a1854042802f01060454806408380b2185431486270c5a09c401c80450fc603340a88053010a00bc05e8435107604143c68649010502f6313803900b201143f185f724d2146c29180bd19da3cfa05ec0590a46146c30a86290c4e18b41388039008a1f8c066815100a617dc9348085005e022c05e8ced1e9d022e3ef84570372022a05ec02f0c2a23da042cded1bbe392c01d86e3000a085c3f2887924ee23dc21a405582de13fc50a404582a2014c08c8059008a00e43f18085005e015405e92f1025e1f7c93c80cf037217b412486b514b6404a05ec03902a2011431680bd0bda092435a8a5b20fd02f602c8085005e00e43f1815100a60464133862d017a40a47e081b10dc6420a05ec045007205440298119046a0074007862d0c56189c31485f70a021dcc2c4926911f60b2417682d6810b00e43f1815100a6046402282710c5a189c0428df31b9e17b428081db046a1624007801d111902163308039088608ac070885511821f8c0a88059008a09c41bb92f10fae041404285ed0252378410b872c810b01640a892f10fbe49e401d80530232185411a80bd086a015e28d857680a70164029802f010a00e43db82670c4e015c77b87e31db204560d880838dc6001202bc05900a600bc04280390f6e0544133862d01063b7497887e30fbe3b4c22b805726d9020e0a886b500721f8c2fb926900a6016402287b702a218b431586270c521b8c1648a5b1dd63b6c797829d12bd014e02c804500721edc0a8826704e218b431586270c5217dc6d78dad1b6a4bc43eb810524d2014c96582c90105021602280390f6e054413881091f6e36da02cc151022a04ac08a80390f6e0544133862d0c56189c0428ee31e163bcc02c812f03721f8c76a4085822a00e40a88267045618b43158627010a413c84a802d0886198423788530fc622ac7f289fd0d89021608a8055010a00e4022815104ce18b431585f7036a00b40978b8b03721f5c082888b1f8a1e3421086490aca3fa20dac5ed0fc608d47da801d0372076c432412f805a2f0c5c54115808a00e40a882710c56189c3148e230d6a04547124085810a011401c81510c56189c31486b522da045693882c914b50216315862722d100e608a862b007209c470e86290c4e18b40a88045010a450c824802d17161f5c0828919228a06d409740cb81960bea08ac1510c4e18ac1388039022a388c314812f008a1ad40da8e24822b04bc02281150bda141c09780450bda189c05581510072007421085770bb208742968500843b18ac313862d209e27b474f819d853623ea08ac12f008a17b402281510c4e18a408a82ad001e0f5c1ee84d5046904560a886b5025e18a4313862b0c5a011401c808504ce09c41bb8773072a04540da9050822b1ad431586290cc200b414e8b8b0fae1f7c0828457059a095c15f82f1022a08d40ce8877043a04d44f685e30e3a1ce4211421d940e334c09d875d037e254c3d78eca825f00e4138862b1c52452c313862b007204bc8b4416d88ae0672097c0390c5a18ac82b86290c4e18ac0a88045007202140168b8b0fae04141668919057e296c8b6411594b645aa042c267212a426413386b5036a425a01cc04502a2099c31586270c5200e422f8085213a1ad484f81b52145021601c845f008a05440b68085025e17b435a9190810b05b40668039005e117c02281510c5a18ac31386290c2a296c15f81b505a208741e08059005e17dc2fd81150fae1f7c095810508ae090c042834903721c7c2b48ff4843b141c2809065232a04542c4829d0fbe087454341b58bda1d743ad85070a02003c00e8773072a0e4c2108577280e4cac37f848282db00e402c802f08be189c0b6812f231e296c3ad82bf000a1924123921b019d05b6313804504e218ac2b8412f807200bc22f81510c5a189c0b687e51232462409787df24f2033a0b6c039005e21e4067412fa5e21ad482f4115a0ca4bc48c7403984e218b401c8de902a2189c71792f10fbe49e401d8045019e17b471a40cf808a185408a4039808a054413382710c5a189c30a8039019e378c6fd803b25e21f7c93c8115025309c413380450bda37fa08ac5770a36141c05e8434807320ec3eb8039008a054431686270c2a033408a803b044a10d4187851b02ed045641d82711bda1ad46f781150a0e15dc2ba8df3001e146c2998773086a27cc1ca8d02822b17b46f940cf8c5a09c40a88067020a0b3496582bf14b637bc041c03b008a054413886270c2a296c72492f10fbe49e406684350a3615dc2f68e528073054413382710c5a189c31480cf0072020c1718e311bfa392c5c592d50fae041416692cb057e296c72840cf9b8636f46dd8dc900ce00ec5c587d7020a0b3496582bf14b6372a041c0cf0a4601140a882710c5a189c6f48e2f063e0a740418226819f148c01c815104ce09c43168615019a10d441d8843020a1e1406c8de300ce0b3496582bf14b637ba066c0450107120405e85028103019c227404582a2099c138822b0c5a18ac31381930552020405a8b8b0fae041417b862b045609c413381510c5a064c02280810c52) (ReplayFast.packedGroup 6 0x469431681930c56453c01d927b0fae0414853917500ce0b3402d92cb00e5004602c800f007208ac314801100661d6c86190ef0e4643c2019c0110c5a08ac0078193007218ac31485f70c2a00cc22083470fc60aa4031809b00be3c0478e92a71dad026e84690ab0dc6026a02fc05f1c7644a49c186e323590216848915100be3c1a031c7e524ee08943f58457010a44ac84691291e023f6433582cf00c61b8c8964085863638f41a78f1e806718b41158193007218ac3138629010a1f9493b8033219d021601c822b00b5020e1b98df880b7430c84390db00ce223c82592e11fa20d24878856912f5004602c862d0456003c0c980390c56189c31485f70c2a0a74139844101061f5c08280110212021402d829d01061f5c08280bc810b17dc2208a5b0eb60afc042908d2156026e39190ac8023185431486270c5608ac01c800f0c5a064c14e80830fb620243eb81050bee09cc22080590022026c05e805b857e09543a140118c2a18a4313862b045600e4007862d03260a7404187db10121ea43eb81050bee09cc22080590126026c05e8743026612e40b7801100b6043a008c1bb03821ad47598ffb1f26454401a848b13b6025c00840bd8d6a45dc16690a88137296c3ad82bf05f60214202908c810b0b348bd91190e4645e2041c0330442478488740598c5a08ac0078193007218ac31386290bee016413984412352455c85790f322fa00cc3eb86b5020a083c8d74073857e296c8d1405b858a44a202cc22b001e18ac134933f0089015e08590ce808b05c48ab4033807603a43dc927b21de0a748d2402fa21e446422f8e14805b1ad48c890bd20fe45b49748f30801f01140168269001e08d4019802f0bee110401c862d0c56189c31485d5010a0eec0418847019e211421580568067011400785ed0469003e017802d007218b43138629027227b40198059063a17b4007801d111212ac13f88fb05020c6c14a4059806600b409c89ed026e09a401c862d0c4e18a402c84ab0ede00741f8840d0bb6094c0f683c280b300cc2f68888806700b409b802f0bee110413480390c5a18ac20a80330802015e865911700e6448a019c02d0072105409c89ed026e00bc2fb844104d20114316862b0c4e18a430a84ff1da2015c02c805b01360c747478eff09160a84019409b80e6026c8148e771de2192c245829f006a037204dc31b053a088420384fd0fae122c22381051cfa1e3472f4073a11e411c9748f0280b71244203848b1d59016627f8ed1082a04e486c8059053a0a7c7364059880e1a0434885a480af0a54203916f091639ec72e8ea91d164ba473a402f8bee00b42208269008a00e4316862b0c4e18a401780570bda473202bc6290c4e18ac3168039008a00b413485f7088200bc02b85ed2271015e31486270c5618b401c8045005a09a42fb8441005e17b402b90bb220a0afc1628a5b2391015e313862b0c5a00b413485f7088242ec8b4918f20fa0384166402f846a003c0178773080244e2017c5010272310c2c48137003a1054255857719260fc42ba83e9081a269c4f985db05ae23ec14082ed06f61a9487f402d808a00e4316862b0c4e185405e933f01361404240802d00e615dc28d802f1c32447422f9112805f015c85c802e80af41746f6845f209d00be8a180591c4500b6022809b046a189c31685010b12007405e933f007218ac314802f005a015c8a38e2721ae414c02d829d025e032e0f685de805b08d400791171c2240f485f8773005a2e2c35a829d07fe1f6c88a88090195015e00780390c5a18ac314872300ae178c066831b053a09fc0c184ab0ee5033618e905720aa1ad47744057807217e42fb86830dce1b942db871d10c610041c183d303ba17d2017c6150c5218ac31680390136140424080bd267e011411a86270b12003c330802f0ee612ac13f80cd022a015c171812505da1a0c16b824d06fa1fba092c6e70c31015e02b8100822b08d40078115053a18649308422822b379c22f903e8203479497840cd863a033418d8e0108be4302066d0e308be383204dc0bd267e011401c862d0c5618a42f6809b019a00be99f818300a61ad4080802f08be464416e8a5a8203386c6f98e53080a0a749788a5b28661f6a066c183222e415c71481c5025e016c8a5409b8bda189c99f862b05e501ce31386292316026c22f8e4a80b300b493d81c502da1f7a029c1151ca900be017845f1e2e448c832927b0fb20d3a022c62b019a0114029805900e64cfc0c181191b6d01ce6ff81131df101660298045019a09a484581191df1011608485070bda033401c862b0c4e18a40228269082a0164845404582aa17dc1a380cd008a428c22f8dfe808b042428386270c56140c2de81290bee0d1c2fc80732466011408085d704ba09340c181c3024a04ac6d583f30292242a0aac5f7068e03343158053213209a40c1812b1c51033608485070bda03320a8c78524f504a6051809d097904568b7845f2329038601d92b6819b04243138629007218b43158085019a0384041c5070a0616f47688069008a1a9c450834301050386042884725dd033e01c897b04c6296c2cd86052591033611e80bd807217dc4d0408b807610d2042c0390829020e0aa82e680b304242838ed10a0616f403480451f7a23cc353822f192615cc24793ff127644f2029c1091f6d)) (q (ReplayFast.packedGroup 6 0x5bc27f90db21d2037c0958063109d037e01880f080bb02340539327006208240b784ff00ba43ac86d90e901be03c60f880e3888a293a06fc627142648a4770884e80bb029c018820900ba284c057832505de012c5818b0b0d4a15e202ec08d0002029c9938031041205bc27f81f1149e11148b9917500ba083c77086a522ed017604680a7264e05bc27f820903e200c4527844522e616f402e81250962163424f813f079e144c2ea85a280bb023431380a703e200c45278445264e08240b784ff0b7a44fc02e8133096e16649148063252d01760468031041205bc27f813f1e1e031c137823103262aac04880f104e2037c07181db028a446402e8fed25fe3e12053c08d041205bc27f85bd0ba6029c06280bf0266053411781d30442293c2c3822301e225b411a84031e3646648ba84d300c6468a111cefd21b643a42698222846b02340b784ff014e031405f8133029a0884063810904622afc34193e90b4908c617a825e845f02340b780a7018a02fc099814d0b7a13fc3cd822d811a08240b784ff0406293c10785870d4a43a4111c06321d9029e046816f09fe04fc03480a7044e167423d82230b86024c115c02514d618346c14223811a05bc27f82090445089e04684ff0ade16f440884bb024a4eea111c08d0b0e174c1fd810f1b49029e046816f09fe04fc03480770b7a174c2b7803f255636c4226808d02de13fc9f4808d02de11e427f856f02ee04fc2e985bd27aa0824084935b0afa161c15f83fb0926029c087926921d23abc4f9856d13961c1c24f8ccd229a064c403829b080a2b1c4998acc841302341038209006205bc27f8a4f27d203242b94209811a05bc27f856f164616cc1108b03149e02bc9ff820907c622fc4c3822284430e8c04641f180622c1c0f88ab4843b02340b784ff0282035c06380c5043a2b1456c82210696151458182a304474fa45944221811a05bc2de879b149d08760468a13031a293a107c45315a5082617782071605080e0b780c70649077623084651c7d0766101819483af04940de415f8b461ebc0af41c39fc23fb422e8ff6836b24ec07341ad88da13cc0854155867a0236193808d07aa348c0aa81c28317195c065c0cb24d105560eb818b02aa06d20c5d3bd064d032e03784e4811b075c0c5808d035a032c19382d307da07b41e38795070647640da40f383663e42065c0cb0316215c0f681d68197032c17681c301961a0c0c5858710d6081c07984da8197032c0ebc1d7064e4ef436b818b10ca02340d6868906ee0df4127868d10c60b4c11f82d683af0c9c04681ad0d124ef436b85b90b0e108a0e1c18b011a06b41e381ed0d11032e0c580ca836b16e40c581ed045a3d343ca41b19c9e46a4231918e833b13142084197a6d204960498124831702340c5417188b63762046c1fb02e21cdc084808d148105c60fd83e50d1105b66f081bb1c3505561c483830ffd052603a926c825f04ac30b86668257003c914404586560112094c3890845042e0b7810b03da28e2085c12914ce05bc11a879914f6331454983890dce042a094c2350f320e8453d41258092050a08ac10f001e0fec91482ff0ec5043e0078b7282171bdc53c40f7851a05ba073d133222e117489140e1a1ce117486c40dda246075c88b40cf851e1552066d1610732391a05ac3ef016902f67018e0508ba382204dc63305f901ce09984b912a9007600e80638c9a016e0078666803b018c29a813700b601cc00e8f2508ba3c4a00ec535017a026c09c801d04d6033475c917f257e41ca066c45d262e3a9c967905c817b03dc87a401d826e02f429a809b00d604e408482c3003a3ae48bf9131006a02643258405038241b468488071f3607640a29073032e4bfc8dc85690e46001200ec2c3026e02f429a813902121174753911d080a07044038f8920ba463c01f85ed003a140204dd0b108ba427200ec4ff003a026c52d8327203a0fc48ec823a817b05bc27f84e3003a039c04dc5db25be485a039c139026e04248698f0b1d3e450c84a9159013218fc161931720da1f9493b9391209e09ac889840522d217b40f6883727521dea02dc2610b0e016c2f691bc80c714d409c813700c601b432c88c7013601cc96e90030212098402d805503760994898407388ba01ca04dc06d026e231c09c90d31e163a7c7f281db04c2413c15b829b154609940dd911280e73c4c7f881db1d4e437c13082b7090a2a8c0dd82652239018e09c813700c60424039845d1e26437c753909d04123fc2039c10921ea3ae4792917f25ba42c404c864b20d9018e08490d31e163a7c8a18fe50446425202fc4af0641016e02f801d00b5017e00e806321ea41cc0f6816f04ee1624129886304a20a6c02f84a91d71018e7218865070e06fc13e8277155a3e6a02fce4322b2117c8bf834711160e1c96e886480b741cc87a81391d720adc0ce405980b2016c8bf845b2331016e233845d22e901668ac914308c2453a019d16d2322117c72940118d6a015a007c22b001e18ac008933f04d2189c05a805700b200cc28e875b0d6a00e61988e3a806708ac00786290c56004499f8269054e00e4391802e80230164316822b001e064c01c862b0c4e18a42fb8011224e453c8d290a7007649ec3eb8105006611041a38e391e364e0c02f875b000900ce01c822b001e189c00891270c52) (q (ReplayFast.packedGroup 6 0xeb41dc81cd0446034c15a81cb004a08841d98413060e04e402e817501363384189826d045215cc0d2893b01b90c4e2d182210272088c02e809b06264af2183c223268e4e543dd804923fa17e411e83f3048614bc2d183ad07720c1c0ae43138626439c2328e0e86271afc00085a2860f0ad46d142ab9c8e117c8b042a5847e0ab214bcfeb08b64002119c1ed16fd038e071830483af13cc1e6407f80fe282410986c6824f119c18940e592ea08ca04dc41902dd01060f6847680733fc422d8fe4802310dc01c80b5086e0042017c5130ae5004e33d8221043a091c009804120ea00bc0f883250002222c0de83070107168c2b18157065500be0098d150082004c96481ad20ea08840de806317b2016c3298039052618044e780830e8a0a9c02b82c500a21f943f3927710120d4c04d826d024e4b640174051810600e407289191c3d010611680130442010402881f1064a222c0eb40518082004c1108051067634541984051808205bc004801304420ce40288297037a0e942b381c106e90a5e10e824702de0a5c0058d730a5e0a92028c16f052e0034146833d00a2002400687bb037a222c2b38cc11d921e4c1fa82aa80a301446b9823f12720d8c13b433da3fa034415781bd1116159ca028cc0856707046e240418016091c01e8041067a0c945ec805b051a273c43d874d0fe22694159434f9f1e0704892433d807a00fc1108093035a067a195c15310a217fa0c0c75f030200fc0ccc3f50332153a010c0210656119c22d91828657451c230915c841b433c8688461219903fe1958f8e81d311847f140a1a1d245340c981bd02123c6409e81db04ca449407481bb080a1f6c3ea820c80cb436c22e90ce8043467427d91788027004c123821d044200840d680ff067a0284313922900c62f6402d86530526273c03287450e9a0d3c28e803901060a9c391802f04da015ca1c8353855235240c9434f8f7641d48fe927f06b90286050816e867b03fc24a8021067a01a435381ad0442067a1a5d17b233e11748aa433d80d22f6402d826f139e12543a6927f11d90cc619881bc86730884198c34b00b508be84d845d212104f68a6917321d242949258f1881ff008412381e5045a0a32050c1bd0fba35cc83a8ce10a5e002c15240218026091c10e8221064e0c940de8307004225b411f8241004205bc11f824704420c9c05081e5045a02e418685c507923dec0d98fe08143008410e824704420c1c4b6832500260c9c0de835b064a004c1108327037a04cc010816f047e04f410e8247060e25b433d80010b4607c400580ef08e2028438880ff045e1a7464583d5141a1b74204833106720cf47be84611ef103fe0b780b9061a171433183c922a1008611083070cf60004123802101fd0c1e201856b27ed03fe11080ff04ae1a7207fd35b00960c1c192801304420c9c0de8247043a0d4c0b7857306620d3c135813f10f6035c94880ff077a102c20d8a4f0b8a0c143fa84750b9a111492f40ff81fe15fa1a9c22d082d0d3e33d800108064e642f04307864a004c1108327012206f2009c221060e088400984510697095c4e74013843a091c19f823f02de0d2c009806f27ee4d746768ce0869749a44e7822f05190cfe0e4933103ce01d44e483f90a424d7219ec4f30f0106860f8834708a249a40d093308673116c233833522350cc6320858506573e1422e8f7a864f049483a432583e2016a146c28d03290c7e328805a863708240e6921886170c2c08584f118a10c2e27b84e714f90a969fb85a283470a940d1430783e22582046c41d01190c061ac808c846708cc046405580aa023200fc01f01190bfe261808c85fb0eec04642f7a48a0232178ced101190bbe1f0808c85db0e04046412382460232143c28701190b9e48e808c82a7054c04642e39022023216bc36901190b4e19c808c831b0634046402380460232168c35301190b3e9ea808c85930c2c04642c3867e0232156c4b301190a8e20f808c852b3ebc046401980320232147c97301190a0653c808c84ff26740464267a3d6023212fd05901190976918808c835f06bc0464257a7d2023212ac63d0119094e3cd808c84a34d44046424fa60a0232125c497011909262e9808c848f179c04642438bca023211fc56f011908f62dd808c846b1dac04642318bae0232117c771011908b63b7808c844713fc04642218bda023210ec5eb0119083e2f4808c841316f404642038cc202f4232846b219907c6764804b139d07ae04685ed038a06ec0e08e0f1fae3db409b824a83a707ac1ab84b5234105362ea808c81e30c1c04640df811a17540a6405d811a05bc27f805d028603140a085bd01be174c07880750ab610cc4b0894b24e2168c20182b881e302340b780df09fe15bc02e81430412017c10e805b0256018c0cb80390d4a02bc53c84930459017e04685d309fe050c0628141037a121c25884a10bee17e415c87ab00bd037e046816f09fe01740a180c7041200c41b580f10dea0c942c380af01be02348b9917d0bce05361fd810e81e302340b784ff06d601741048e0721b61194078405d8b0e0172053c7352775017604680a7264e00c4104816f09fe017433d80f1029a037c8b9827104de44640c98589080a0a7455f414d811a029c018820902de13fc5098203064a12e42c4939b04de3692078c08d0412) (ReplayFast.packedGroup 6 0x8f4111802d04621de41fa81e5127222dc9fb8082805b0074016800d00ba08fc12580e2805b461c8c886b921cd0076011800d047e00cc111801d03e2023c33687110bf60bf438f802d004e1a72016c00d006604dc3e6884c804700cc09b802d00c6008a016c67b001a146c04d810901ea3aec87e8f2722c2026414f848b006a187441f80ba804700cc09b802300b609bc329802d004600cc138800d047e01740f590ca8067026c09d8061019a032c11080cf03061ad401940cf8446033404d813b0196033c02d81f101a7088417940cb801a026c11180cb09ea19e4300894701b9033e06681350019033603080cd0c5618c411080b6819b018404d813b001a088c21f800b0012001c056894727ee1804110805b016f033c01180d4815b08f412191e880c3018c0b9809b0276088c05682dd04ee1eec0308633011d02b60b9809b0276088c52d808f00c21eec21f91ff001204e4056406189de03d41108060802f45fc22f8e42801b005c031800d044607c402d8016801b08840669105019a02dc111800d0876005c04d81832212436474790e7026e09c42458eff082a134c62880d304de2eec150831c81a7090c04d8223077e478c52240cd816e088c006843b002e026c06686b500663b148b68271053e122c20a913b080a25f45d640cd816e088c006843b002e0334179918f22d204dc1388f2d082a096c269832c819b02dc111800d0876005c04d918922c63af422f8e49026e3ca4134826f216a4afc83c40b7802e026c22a87b70275005e05b80e1002e08840b980ce802f038405b8223001a10ec1108157019e005c030c0cd1c86456422f917e802f04dc0ab82210486083c111800d0876038405b809b02120074148839d1d7645848c38f27053e122c01a809900c202ec3d280eb0b4650343de80d3003602940aa900903b6256459c8017056e0efc0bd8fa081d7026c1108ebb021204dc793809901761e94111859d01d640240ed895916721dd44f0814506b5055e11080b721f9055600d82210446327c02e8d050b89038605b82230026038487e40eb8abe055c0a940e1844607c40658223001a10ec0478013016e026c08491bf1d7602f48c381370c863c9c04c84d3058e018407587b1114a038434d86690d51038604d80b70446004c75d8243041e003433d800100961a5c0e7866f1f42168c01f8db0816f088c006843b01ea004c0f8808f0196038435c80b6811f088c43e804b011d03d607a8155003a08840b980bc82ab1afc110817301c103d607a8221004503d611080d5a3921ae488240cf804646f205bd16d08ba4642011c0230d621afc8844023a37e1ad487e400d8bf217dc0a6800d04420bf43b383a7004614140be40238136053400682210ece0e9c11182fd001e0ec44df869d0046098c0aa80d5049617e430580d300ba10f433181a3016d008e2fb8223068e11041bc400d8442083c52d800d01ea088c17e801507f605342fd809b027632cc1da83ab0772033c2ae8518801b296c00683010bee08d42fc85a90a0a25149ef858700ba15cc0bb88450ad20e5c274400d886608840068063004602f20c5c5871d76073c7d04023826e296c110802305fe083c04d8007001a0fec509814d0bf2088c02e85730e1621142ae85a3048211cc23f80a505be098413280b900ba296c509822309c2068c20d85c5003a16d41e4862f091a0d0c42e893b11a2282c0f1417588361b9405c400d829a026c111843d001600243de8007001a083c2d1400d844610f400685fb0a32157417f41738136062a09cc23104ee09f491692568197026c0654135813608fc27a822101790376124823d2501034e121820f0016002423f8d70818704dc170409b8486083c111809b07e6027c3008221018634544958451002a002411f805d027205d410840c3813608841f9860102720c1c02d80bd8186461c8a5846b1c6902de8db918908ba458a04dc09b0442045204dc22100ba02dc04d859f060e04e4069825d0ac602f417940d38442017405b809b026a05cc0ab80d30ea2066406e8847034502be0e880ae8347088c0d0c4dd0b89066609a8223082a008c364812306be06a420983d51b45034e2cf80d281bb04e411080b7060e0374179417381ba088402e80b7013604e405e82390a6615ca05ec139060e02f4066c6bf019902f605e820303723f4a06ec22100ba026c2cf81391a2a11449358603002a14643d7821081870aac22e84651c5102de111801303e2030c05b80230e22092a061c223064902de11180130136167c1838135016e012c15882af01860a6406e81e50ef206840cc9031075e14e43d78345072e06d206ec0b70096088c33d809b0a1602a427080dd00ba293c20d85c5060a11d439885b50b9a4d0206ec0b70186088c009809b0b3e04e411f856300ba36c410840b78446004c04d81350d3a02dc2cf824f03ca165c3aa40d38a6241c205bc1390446368c009809b0b3e02dc11f87af0a2601740d48210816f026c33d822300261a742cf850b060e02a411184e100ba15cc52780b90b8a158c2d783c9081e11d442d80b710e61b8429382d5065e13e40d982f51f9d026e2d180010cf6168c00083ad07660724111822108261d5c04d80c30345026e2d183ad0772073411180d3056a08a4110809b0b4607340e58025075a1d5c183880b02e6489c189409b8b46)))) (q (q (ReplayFast.packedGroup 6 0x7a42fc85f7267600a429a86af045a095c5098073009e01948d240738b1a4cec03291b8809f118436190de80530034014858d0572010c0f485f90bee4cec02780b50d7e074c03990ee816b0034014858d0572010c0f485f90bee4cec05a81d300e71abc116825714260196471828503ea0172027c00d0052163415c804303d24cec36086bd03a6023487c85f90bee15cc02e86af045a0b0430d4029801a00a4350804f0572019436086bd21a2116c29a90dc80cb00a4350804f001a019435f81d3043a091c15c805d01a60034039803d007e3692039c00d04d6064c14e8d770a6a099409e813300e6057c6d240d3869e00fc0694065801a0ae429a8034809f0034138812b00c6016c02786510896019435a8e4d218501968948723235500a6006825500960174032827104d204ac031805b0ca24ff4225828f07520e9c0bb836d03e624ec35a80291ee90196048800d0572039435e86bf08660192072c00d0572024407286c121a2116c21990dc81cb003415c8255012601748a690e901a609ac1328397032642941a492f10fae0414825825922e62dc478c40d3a24a0d3c0dd92fb1fed02d600690f90d824672055c2b31c2901360df81c51edd00a628f82f509d9005e00b8089005202d405593690092013406985f108c63a9c0e78f888157034c0448029002e02d405580f308c6039407a824701c2047a07ac017005206c2072c0f3047a039400b80d308c608fc2ab8445005202d404487b51f2206fc51240f381ca034c0448029002e02d48ba87b51f1204b40df85c881cb02240148017016a02ac06e82a481a702240148017016a02ac06980dd054a065a070c0491e864da41a0938e81bb091c0cb8143024a14bc9c78f4281a700a400b80b501121ed405580d31c9e091c06e8dc9039e36a206ec0490b7d034e00b81ad1c71022600b8029011238bc71c84611c850226044821308c645fa044d19908ca45d200bc029001a022406980170a0602ac01580dd095203842c3917e81c311940e78eb88057083c12187dd0a7e126401585a281bb3e6c2328f8881a700a406987b504421cec26782211d8502261108e4e805701346d8402980520c7c01582211c9e11ac11091bc80570c7c0148311062900a606e858701120394079933f216202ac68a86e3200600141aa82170fca1fa493b931f00561524124855b047e26149c7814b1f363ae48398787005218542fb822524d20c3c497402b8dc6001499f90b11a2a400c10b87eb08ae02ac056919901c2272429f8f251f36045c01540f3a6c603962c3831f22b103762c380e522b21f8c06e40eb801a140a072c9d905a6002493485f7047e10ea06ec0dd02dd026644d80d88113161c7118e430c56194404c8089087d0266328862b0156409c938933f068e00246fd8db503d20bb424c84a11c7236a40888c030132062472440e1a4d611442fb83da815b083c1218499015a168c2ad926b08a200546b64017802e456471184652285005e00b846b08ba38ba066c0390a7e08fc0668059264e122409380dc819b00e429f823f019a409c05a40dd9fca06e471140cd807214fc06a80cd1fca06ec138911281ab3fe40dd8271224d033611f932508b63fc40dd8271223900e611c8039047e035406680dd1f364c947a48f8908b63dfa06ec46708c23dfc0678f8881ab08847d34039847e08e40d980dd019a035480193251e9200e206ec2212021035623384611fca033c7f840cd81e63fe2065c16f037607146dc80cb1e72033406a40cb82de06ec06580d59e7608847a040cb82de06ec0e28db9019e032c23384550669033e037804301c90336230845b066a3d2479b40cb83763cda061c4431ec63d9405b800f04e24cec7ae8f690e4648a47b540bb817611842338f7881773e1c22d8f7c816f3d7c22d8f60814b0f146e2409b8136029405b834b08ce11848a440b7814a026c110917108ba465a052c0a5013602dc05d80c300864eec00286bd22f5030e052804301764eec00280b70136118435f90f08177026c05b853f0176029499d804303660704061846123263fcc89092c904ca09ac850906321ca03643eb8105262e3c540e781331d55030e99d8043225a46c47ff826504d64b24856819321e203643eb8105262e3c840e781331d6902ee7c584611f2d02de052933b0086003411092c9016e010c0068095002a09047d681b3202d02de11082430a3614fc6d082190c72250a052c09b014a0774719821322f5029611091970442119472b409ba30a026c722845f22be06e40df9007095a3e7a04dd1851b12029404d800d233e116c8af804313164eec05380af848e0a9204dc0a5230a02bc8af845b01360d2a057c04327764b2429f900703663e7a052c09b233e001436090fa813708848e1408f893624aa030d171232e117c72b4035801a00ce03290e8805b11942308dc48047461c1098e34803b072c289938e801b003404d801d047e13d200ec033026e003404d8223003a3d24021821f087e17ec2fb8221047e02dc52d82fd0e3e008c056896b03960d6a011c223008610fc09b800d04f202940f0401d844200cc09b8023003a00b405b805b0ca602bc00680b7006609c406180910126016c3008243000208fc09b823d044600d40d484d7010500d602d86530bee04bc16d402d844607c402d80230002003411f8033026e) (q (ReplayFast.packedGroup 6 0x2e0349001001a342c033853500de241c993901300160974047806480d701a4075900080d301a47f5806b01423fd42318de126764054138812b1fba1c8c80b40a180d601a49b18fea80d701a47f59009042611846f08ff5267610c480a8721202d01a6034842909c2045c22a811c80d311a46f040679bc2342c2358feb00ce02b4108816e80cf00ac2358fea80cb1ac4808405981264aaa01ec6a304960a3200ac573051a01cc00a80090a5e049401e8001084a161c1c29198807b0a341c2805d002a038c8b986bf21b50056006828c801300d4004800d051a00f400483f500b21de4110800d0029016612183f503ce0884006824d05160d940d7403d806a0024006828d26b60024110800d16ae02f201ac009044210541ca8393041e15cc006828104a200d40cc8547046e1a9c05e40358da60942019cf8308ba3e8200ac2870a050026004820d015e00ca004c003055a06f401a82070262289400486a701ca04b40a98b57009e102c6914009800600d410382ad0262289449a81bd001201ac00a80f301d100d61568003048e15cc0de803500b200040328c99007a100c03580150f5e019a032c003037a072c032800900d6005407480690012005411b828d00620e5409740698006019e07280b080cb000c0de86a7039e02ea01ac003037a00d40348c990d4e067a01ac67b055a000c49a81bd01da00d408c82b900ce1afc222844900ca12e43ad8a251932026c035854d01d101960de816f02160c6464c806d00d642940748185259900d60ee845d1e31000e15681bd006a019400980590142013c13580c10326000c076c6bf229903061568065002601643608034814301740de80930369000e156803500ca004c02c81bd0ae6091c00181330d82019c22e805d04360a7409e80a104ca03a40c0834e80cf1afc8b9400380b200d40de80030d7e1b048b940038122000c09f861d00ba024c11e851b08ba116c3f081011396064c4aa826b0f5e020c3204065837a024401a82ad048e15cc28d8481000e04d413581d103c2019422d8625020200ec21a80591086078c3c280ed039501960de813504d607440f08091000e00d415682470ae6019423080670fca49dc9c88e9b03c61afc02c406783a201940de813504ca11841178067012600d41568573047a4c5c16692cb1e0e0afc8a8813301f212e40b0860701821492032c1bd026a09ac0e881e104ca024401a82ad048e15cc849864b00ca056c01b816b0fca1e3478481330a5505ae003803524ee2e2c02c81e30a5501960de8135229a09ac0e881e10122001c01a82ad048e15cc05d816b03021ebc01080e90c4607a43f2927725a23a74251806483d307440de813504ca424c033805d006a0ab4965821722b61d6c04d41e18326116c230904c83a306f409a826b03a241241bf905a83a306f42b982ad048e024400381e103c60b8c23d835b03a204fc02e8093006a042414d81e90fb620240fe81cf05f602ec15f82bd2552152a0f0c03500b21b040f041e981da4e448a0413580ba06f4049804f025e04d20f1c23d0e06128c9cc41e1a2e61afc01a41cb839607420eecf111e1e119c78241d392760e5c02741d19d463a942338e9883973abc22e8e9a81f7247c12f80fa82f705ec2b94081a0964d3c04041c38132412a0dac1bb026b04d4074419d88b613142638f0c82c30cac17540f981f20b8a02bc19d00ad001e0e580070e0605820d8cced0d4d06b6088846908c63de20d4c235003304ac0318018834f29c40f7828483470c5c61f415383fa07ec53e401584623ef404a81e5002a054a0ccc5150a2215ca017c517005d060e11f890e82bb101c0ae828882fb46a48c7845b22d105ee00682a482e7368c9959385034d05c600681d282bb0e2c1c18ba282af465c8da84631cad029601681b3014905568be918708ce452a072c0e9036602ea052c0e501490516714821322c100ae5db802a827745bc8ca845b236504e66e1813788b6370209ac12d029e0caa097d3270376013a08bd00108ce4022074c1c3022e03a47ef40cb82de0704065412d838202ea052c0a51bb103960728fef04263fb2093c04306a1047e0f281e707f20d7207ac0f51fc20d846ed40f581ea118c2348fde823b0a5c7fa411788ce116c7f741119ef6371422f8f8481d303a40e140ab87aa09bc1388df700261052052cddd08c2376a016c0a5005a3e1c2318f8e809b0134055402d814a00b41098f8481ff19744234049809207a42fd9031272a0504038815d029a4e3a05dc0bb01fd03d60b88dd681e7061451d40e588c611947fb402381e6008c07284631c8d03ce8d0917d08ca3902072c4610045013e027811c816b452c230916080af02d477d4029801a00a402b40b58992104201ac00d016a00d2069c23f06d502d610680af88b6119c86e4073801a02ba027c04f08b6119c88d40658d82016202fc00d024a07a2027d11108c24432014c02908b611a470240299c06118c8664005800a003401482b902822dc40de8573001a05041008b7100bd00a6002800d00c6016c3288197002100160068029009e019403982710256016c893800527fa17f2039c00d00e501960278029001a0194039c0590a6a0ae2032c04f005209c4095806300b6001432893fd00ca437c22d90d280cb1aec2a987232389013e006858d03a600342c682b90086) (ReplayFast.packedGroup 6 0x14c0e98005034a0c6c009401f800e00340de805d000608fc00e8093255604b4027805305460e543508032803b0034003805d01d206ec02780e5000608fc0bb8395066e008400e8a1304ae05d200ec053000e003400181bd005601740728093047e36c42b6875b0482006c04882b900324d6c2e14019843a014c00984a30641005608681c50376070407a893d1b8604dc0884007802a001c0068326802b001c3dd86350fba006400e823f005a09dc13e801f0a8635f414a82b7072e07dc00a402d803a14bc11f823d000e0064029802b0086033c048822d087e184400a85f90b46251c423401f803a08fc0038635011a1eec3ee816f0032003413b827d002e150c016816312120e541c882cb00290076003800d0401001e029800d024a001c00e859f005e029c39980bf06b50076029800d024a0c6c00e857313560064029800d000e4cec3a0801d00be0b5c02e85f90bee00142d3838502ea161c8ce401d80a61d0400c800d0572014c18d800706b6007429f823f0e8200fc00c801f1426063400a401f801a04fc029827f0a96007c116875b00ba026c01e804903fa3162024c1fd0e1e30ca01ec00d040e067a003c05d001a050c029803f00320494003807b271e01246d880a4800f00340a08bb7007a001a029c24900e615ca01fc00d01a600341cf805e807b01c46704019801a065c0068019024a3d0a00cc07300320ecc087401980e614bc18d805b007a0034070801900c604ac00680dd027e024442780df020d00f63a081f080730c2401c81b31f023e542338f9c807340147f384671ff900ce0bb800d01ca008418486c903362142015c17b004615a4019802b0072116c214800d02aa09bc832823f232e116c8738429001a0554011805b04e2018c31d865300c2024c8c890a325560b141a6824503aa3e3201cc02b004600cc01e8039016900f601c802b21b21aec031916c80570034015803922ad00ae011802b0067159c0bd402b801a45f422e91a104de064c21490f300563adc09982a51e4609a42b990af0492492c974827f05262f640be402b801a008c15281cf00b23e62011c0230032036a011c023007a00640158587001600cc9988fbd0462047a019ca4d1e4e076c08c8a148057006401e802b0046002c01f80330a6a06cc7d08f6d0d723ea2019c1b300663e3201fc03f120e014a030d12308b6445a029c009047e06c201ec00d004600f416182a50ae604cc113805300ee4d74282831f02e2273c220403d80a6003401582a5266215cc124827f02de0c7c01e800d054a15cc124827f02de0b3c28284151aaa2d7c184832280ab003409f405382f60924006823f0056002c16782c304fe16442ca850502de06cc0dd856d025602ec073907b05d20e5409d935b02e900f62e281d7017100ae011802b007305ec124823f04fe243a015c039004600ac02189c1012a3ef4036805304e2018402a803d0fb90186011804326ae025202ac05520ca3e348518f17232a461c03090e680ab01542308f231f3242bc8d9819321e6018604c931680ab470479390b320ee3e8487e80d90c964a8a029c02300860254036803900a608fc2c6827480a7014c0118043012a01b47de89c1007200ac005811b267615cc07d851b00aa1cac0c3818500c23b3c7c68f5b088a11242309367018501860db9123227a070c84740558b9e3e6410591b280a71f74015803d84120b3c9cd40398046052c135853f004609bc4e0802b267600e4393912e8073002c2e784e908c23e340db91228057008c10f804300164cec12189c100560bc4093803d030605bc7a187bb087a03ec00a8039030a27ec23b403d8046010c04a806d0056270400584a9007a011466381cf19ed011624c820f048612941c685a2807b090c015803d05fa250a01ecd7519ee34d46d0814703662012011c023008a17dc01e9347003200ac0c5403d8046083c121800d0016014c01e8661017a0cfc02a89c90cf2052412e403d804601141078243001a006405e8657067e00f48df4053808a17dc301863b001608440338065063e04ac3298061037205b471a8dff274215341aa821700a61fa4368871280cf084402285f70c06002c33081b9017a05b432d93a100ce395a022c0230486002c02d8045017a0d1c0f2805504221144934823f19d901960dc8e4680ab161c7238f270226076c02a40458046016c015821102de12a40c54023808a1984011806500d639042338e290cc2008c03485730aca395c934935700cd01ae235821322ae1b8c8da872100fa46ca034c23f08a1019602286610046196c034846b0426455c6c091b500ca2802034c6610046196c7208ca71cae119c714806500cf1c8472a40658bee180c29e93fd0df615cc21d850505ee127c9ae4045801601147208e4700ca011402d8e4680cb194c32686510c9e37fc7298e3502ae0d54262854d010101160058065234201143da8f9926c645f409591b52636194c40f90ae80cb01940338045863e0112033c06700ba173a033c7b504210196234814500ca05bc3ee807e80cb11a40a2802300160b446c58023049208fc2b2855b271e052c8e181df1d7641dc99f80892166187c15089b08017002c80480692002090c08a400b80d24004035800d1a16090c0058ff508ba11947f58de12676010c2538943094a049c80a82f1051a18e40d3839520d5))) (q (ReplayFast.packedGroup 6 0x11b40034013a5fa001a008c1fb000d00360f7800680170be4003c007001600349de800100164f7c1168120801b08f40758252801700040098007021629f423a800b0b4a1cc42da800d09be17340b78017002a03f40088825149229fc285814d0002001c11e81c90b460ff442380ff128e028c66c802711d5005e00080070216004c2d288c924dd003600080070216004c00585a50b6a005c0068a630d0e29cc9ff81d8802f0004009823f14fe059450f400d8002004c50f823f0002004c00585a5000e042c93788cf10e623249238a7d05ca02a407e8a490b6a29fc2d881650a5203dc2c08847246a035c0bc400b8002004c11a800706160054006800b01a203ac75b40158002001c07b40138f32001e00381fd000200549ad817f000e0ffc5128017144e16cc00e8a2d00261cc446488d110d222b400f840508564ffc26f85cd0a1a1744141855109961c9426086ca803f00044678841002e289c00a801d145a1b940c7401d846a006e4cd85728013053411f81c900f206a400484390fa6029c0464017800208fc26f8015144a0ff400b40158002001c1ff828c800f001c00a801b0002287c2c38845046a16942dc812914c60dbc146401b8002137c003801507ee287c53e801714fe0b6400885a4802f05342c3810f0606111410380091ad612948b94015829a0a0438d82c9045a0fac104825308a2043c6a08009075a0112003c015045a005c0038019850208b42b48022802f0a0410481c904ce094c22c85690246011406f8034802b000400a84df14e61c3c50f8383030e29f40c888c3038d0056000842b0002161c11f8a7f05b21c5c2d240138002289c4368a2c80230f440ff400f87f6021a006c50511c9002e00080b30ea6042a003c001035600c426f842700150016000810280071a847ca4001800600ac10e809101260004029800d06d625842ad894b0b4600141ad80a3002500160068003005600044b0860106d60244219821d0862014c00d870b000a031c49480f105dd0016006800112c2180400285f704ae1a62002c00301220004219800d24e20ae2001c001000e00340a18141013a01d4001836b1a2a258499f823f0ab6180c2fb827704f605a4012800502ee08ec380822b009600e402e400586520ccc0ac4003800200343db81408003000c0d480070006018c02d800103e20034002827100210016001805b000207c4300805d000e014c0068005082a4acc10e800f012602ac00b8055128e168c041802f04ce010400a80cd0482032a00bc0010006001400780ab0126105410e92b3001a016c0f8865300c601740038053021204cc364804103f2005404b809f0376020c76c8fcb1ff206248054015a24e444c22d911c801f0174003800d002a050a002c00300b600040f8860100c604ac007805d00a6043c427842d0342005c1378537000a000c02d800103e2005c02e800d061a05cc06a40058006016c00081f100ba001c006815d061a0e3a000c00300c604ac003800d0002037c42780f88003001400c80c5017e000c104848100b6194c095800700a6003400e801f000209cc048813306b6252c01785a3094600840a7856d0ae6046c28d85410052116c312803b011604048c5884302a24472014c0190006016c329800104e604cc0958053017e0d6c0178007000a007400f80c50122252c10485a3094600840a7856d06e2031c01486c1228500a602981e50006018c095805d000e00340ce80e3034608cc1518fe51fd21c3c0f682048043008422d86c11efd00863608f888003007c0028003000e00341388001035a04e2000c007003e000c1388063086e031410480530cf6128c00087af1319007e0018063017e001400e8019018a082402d86530c06003c0038053001a064c00f80470552014408893a10fca0a9c93b8623171608940008017061e128c0af401f803200340c98003017e001400e80c50412120402d8653000e014c048813306b6252c01785a30946007c0a78f851ef63d5c7c892e91d99007e003800d0576000c031812b00ba014c2b685730a36035435a810122a10076001805b0ca6018c095805d000e014c006802904e204cc1ad801d218607cc0dd814f1fa1007602b80b7029e0dc40f2821503da2d62002c00300ba001c00680050052070413890c32182116c85f4005818a02fc104800300b6018c02e8053000a0074138809106b6252c01785a3094607042a9401d800a0314104800300b6018c02e800700a600340a081b301ea01c44a58703005e168c25184368033000c02e8007001a09bc1368015802a0502002c15b00060174006800504de09b402640058902000c02d865300c60174003800d032600dc0b28163000a0aec11287d70fbe041493c8051011604cc0424005817e082402e800700a6003433d84a3000200142d1802f037e0d6c70f4005800200340c9803702b61204001805b0ca6018c00380530c4a00140458d591076210c082878500a208941388091061e46ec89381e327f9001601b800300b6194c031805d000e003428d81670ae608943eb810500a200ac048813300321d0c8ba82cd214d000e02e8007001a000c0de823f0056024c10e801d255604b405d804f000a0e4400f860d02ca02e200fc09300a6003400d81cd193e020c0778013813e04fa002c01f000e0034001823f003a06f4049855f0056) (q (ReplayFast.packedGroup 2 0xe00080030442266a002c0010022032400080030442006a001c0070b0e00146bb800121d2004400c816f002e005400582e7001e032423e851f02ee000a000c01900220002002c011001a04ac03180df109e2ac400280128033004400c80308027004c55240018002065200bc001115d005600085c6800f) (ReplayFast.packedGroup 0 0x200440b740018002001400180090ae5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37664 : (runProg 6 (evenMask 217) (s37664,get4 s37664 0) p37664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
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
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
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
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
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
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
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
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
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
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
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
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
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
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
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
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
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
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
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
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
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
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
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
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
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
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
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
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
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
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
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
  intro h14 h16 h56 h60 h64 h76 h78 h80 h84 h88 h100 h103 h108 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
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
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37664 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3542,(R Z7376 u64 64),(R u1 Z3 1)⟩,⟨(R u16 (R u14 Z791 14) 16),Z4655,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u16 Z1612 16),(R Z5559 u103 103),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u113 Z2511 113),(R Z6818 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z150,Z3722,(R Z7565 u64 64),Z150⟩,⟨(R u29 Z1044 29),Z4853,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1924,Z5879,Z1924,Z1924⟩,⟨(R u56 Z2748 56),(R Z6972 u88 88),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z349 u103 103),Z4031,(R Z7679 u88 88),(R Z349 u103 103)⟩,⟨(R u29 Z1260 29),(R Z5003 u76 76),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z6258,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R Z2996 u124 124),Z7120,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z513,Z4336,Z7783,Z513⟩,⟨(R u60 Z1420 60),(R Z5287 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2302 45),(R Z6626 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3325,Z7254,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3585,Z7493,(R u65 Z31 65)⟩,⟨(R Z905 u20 20),(R (R Z4741 u76 76) u100 100),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5615 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2530 49),Z6842,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3774,Z7603,(R u65 Z232 65)⟩,⟨Z1114,Z4896,Z1114,Z1114⟩,⟨Z1957,Z6014,Z1957,Z1957⟩,⟨(R Z2786 u120 120),(R Z7000 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z365,(R Z4080 u76 76),Z7703,Z365⟩,⟨Z1328,(R Z5027 u76 76),Z1328,Z1328⟩,⟨Z2154,(R Z6402 u88 88),Z2154,Z2154⟩,⟨(R u60 Z3054 60),Z7150,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z556,Z4403,(R Z7807 u64 64),Z556⟩,⟨(R u29 Z1474 29),Z5441,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),(R Z6710 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3368,(R Z7282 u64 64),Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3639,Z7514,(R u65 Z64 65)⟩,⟨Z954,Z4779,Z954,Z954⟩,⟨(R Z1762 u100 100),(R Z5682 u103 103),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2579 49),(R Z6862 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z283,Z3862,(R Z7634 u88 88),Z283⟩,⟨Z1149,(R (R Z4956 u76 76) u100 100),Z1149,Z1149⟩,⟨Z1978,Z6086,Z1978,Z1978⟩,⟨(R u56 Z2856 56),Z7029,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4103 u76 76),Z7735,(R (R Z404 u80 80) u88 88)⟩,⟨Z1356,Z5220,Z1356,Z1356⟩,⟨(R u108 Z2178 108),(R Z6474 u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3182 u64 64),(R Z7187 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u16 Z577 16),Z4496,(R Z7841 u64 64),(R u16 Z577 16)⟩,⟨(R u29 Z1502 29),Z5476,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2360 109),Z6754,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3452,(R Z7319 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3679,Z7536,(R u1 Z101 1)⟩,⟨(R u84 Z1018 84),Z4821,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1824,Z5736,Z1824,Z1824⟩,⟨Z2628,(R Z6905 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z316,Z3983,(R Z7656 u88 88),Z316⟩,⟨(R Z1196 u88 88),(R Z4977 u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2030,Z6170,Z2030,Z2030⟩,⟨Z2946,Z7084,Z2946,Z2946⟩⟩,⟨⟨(R u14 Z466 14),Z4227,(R Z7758 u64 64),(R u14 Z466 14)⟩,⟨Z1393,(R Z5258 u100 100),Z1393,Z1393⟩,⟨(R u108 Z2220 108),Z6554,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u127 Z3255 127),(R Z7229 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z768,(R (R Z4560 u100 100) u103 103),Z768,Z768⟩,⟨(R u29 Z1554 29),Z5526,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u16 Z2450 16),(R Z6778 u64 64),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3496,Z7354,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3547,(R Z7387 u64 64),(R u65 Z19 65)⟩,⟨(R u16 Z796 16),Z4675,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1639,Z5570,Z1639,Z1639⟩,⟨(R u113 Z2515 113),(R Z6823 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3738,(R Z7576 u88 88),(R Z164 u20 20)⟩,⟨(R u93 Z1076 93),(R (R Z4860 u100 100) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1940,Z5958,Z1940,Z1940⟩,⟨Z2768,(R Z6977 u88 88),Z2768,Z2768⟩⟩,⟨⟨Z353,Z4044,(R (R Z7684 u64 64) u88 88),Z353⟩,⟨(R u93 Z1292 93),(R Z5007 u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2082 u100 100) u120 120),Z6278,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u60 Z3002 60),Z7131,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z524,Z4350,Z7787,Z524⟩,⟨(R u60 Z1429 60),Z5305,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2307 45),Z6666,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3333,Z7260,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,(R Z7500 u64 64),(R u1 Z36 1)⟩,⟨(R u84 Z920 84),(R Z4745 u76 76),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1712,(R Z5627 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2550 113),(R Z6847 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z247,Z3827,Z7608,Z247⟩,⟨Z1121,(R Z4925 u76 76),Z1121,Z1121⟩,⟨Z1963,Z6030,Z1963,Z1963⟩,⟨(R Z2813 u63 63),Z7006,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨Z369,(R Z4087 u76 76),Z7708,Z369⟩,⟨Z1335,(R (R Z5034 u76 76) u103 103),Z1335,Z1335⟩,⟨(R Z2159 u44 44),Z6418,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z7163,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4430 u100 100),(R Z7811 u64 64),(R Z560 u76 76)⟩,⟨(R u93 Z1485 93),Z5452,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),Z6726,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3375,(R Z7289 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3645,Z7522,(R u65 Z68 65)⟩,⟨(R Z960 u20 20),Z4802,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1773,(R (R Z5709 u100 100) u103 103),Z1773,Z1773⟩,⟨(R u49 Z2590 49),Z6874,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z292,Z3873,(R Z7641 u88 88),Z292⟩,⟨Z1160,(R Z4960 u76 76),Z1160,Z1160⟩,⟨Z1987,Z6106,Z1987,Z1987⟩,⟨(R (R u56 Z2864 56) u64 64),Z7039,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4116 u76 76),Z7739,(R u1 Z414 1)⟩,⟨Z1360,Z5230,Z1360,Z1360⟩,⟨Z2189,(R (R Z6490 u64 64) u88 88),Z2189,Z2189⟩,⟨Z3197,Z7206,Z3197,Z3197⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4524 u103 103),(R Z7845 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5489,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2383 45),Z6759,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3458,Z7324,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3684,Z7541,(R u65 Z115 65)⟩,⟨(R u84 Z1025 84),(R Z4830 u103 103),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1831,(R (R Z5753 u100 100) u103 103),Z1831,Z1831⟩,⟨Z2681,(R Z6947 u88 88),Z2681,Z2681⟩⟩,⟨⟨Z321,Z3992,(R Z7661 u88 88),Z321⟩,⟨Z1203,(R Z4982 u76 76),Z1203,Z1203⟩,⟨Z2034,Z6194,Z2034,Z2034⟩,⟨(R u60 Z2962 60),Z7089,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u14 Z476 14),Z4236,(R Z7762 u64 64),(R u14 Z476 14)⟩,⟨Z1406,Z5262,Z1406,Z1406⟩,⟨(R u108 Z2225 108),Z6570,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7235 u88 88),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4584 u100 100),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1567 29),Z5533,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u108 Z2472 108),Z6797,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3503,Z7360,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3570,(R Z7391 u64 64),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4703,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1655 u80 80),(R Z5598 u100 100),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2519 113),Z6829,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3758,Z7589,(R u84 Z173 84)⟩,⟨Z1091,Z4871,Z1091,Z1091⟩,⟨Z1947,Z5978,Z1947,Z1947⟩,⟨Z2778,Z6982,Z2778,Z2778⟩⟩,⟨⟨Z357,(R Z4062 u76 76),Z7691,Z357⟩,⟨Z1309,(R (R Z5014 u76 76) u100 100),Z1309,Z1309⟩,⟨(R u109 Z2115 109),Z6362,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3015,Z7139,Z3015,Z3015⟩⟩,⟨⟨Z533,Z4364,(R Z7793 u64 64),Z533⟩,⟨(R u84 Z1441 84),Z5422,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2314 109),Z6682,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3341,Z7267,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,(R Z7504 u88 88),(R u1 Z40 1)⟩,⟨(R u84 Z924 84),Z4770,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1735,(R Z5653 u100 100),Z1735,Z1735⟩,⟨(R u113 Z2554 113),Z6853,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3831,Z7618,(R u14 Z261 14)⟩,⟨Z1141,(R (R Z4929 u76 76) u103 103),Z1141,Z1141⟩,⟨Z1969,Z6050,Z1969,Z1969⟩,⟨(R u56 Z2841 56),Z7011,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u16 Z373 16),(R (R Z4092 u76 76) u103 103),Z7718,(R u16 Z373 16)⟩,⟨Z1345,(R Z5045 u76 76),Z1345,Z1345⟩,⟨(R u108 Z2165 108),Z6438,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7169 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z564,Z4442,Z7815,Z564⟩,⟨(R u93 Z1490 93),Z5459,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2335 45),(R Z6736 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3388,(R Z7308 u88 88),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z87,Z3652,Z7527,Z87⟩,⟨(R u84 Z969 84),Z4806,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5717 u103 103),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2604 113),Z6878,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3877,(R Z7646 u88 88),(R Z297 u78 78)⟩,⟨Z1170,(R Z4967 u76 76),Z1170,Z1170⟩,⟨Z1995,Z6126,Z1995,Z1995⟩,⟨(R u49 Z2895 49),Z7054,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4202,Z7744,(R u65 Z440 65)⟩,⟨Z1374,Z5240,Z1374,Z1374⟩,⟨(R Z2211 u44 44),Z6514,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3205 u125 125),Z7212,(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R u16 (R u14 Z684 14) 16),Z4532,(R Z7852 u64 64),(R u16 (R u14 Z684 14) 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5501,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2397 45),Z6766,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3465,(R Z7335 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3708,(R Z7545 u64 64),(R u65 Z125 65)⟩,⟨(R u84 Z1035 84),Z4836,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1843 u44 44),(R Z5781 u100 100),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2714 113),Z6951,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z329,Z4006,(R Z7665 u88 88),Z329⟩,⟨(R u56 Z1211 56),(R Z4989 u76 76),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u56 Z2040 56),Z6214,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨Z2982,(R Z7094 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z505,Z4314,(R Z7768 u64 64),Z505⟩,⟨Z1410,(R Z5271 u100 100),Z1410,Z1410⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z6590,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨Z3306,Z7242,Z3306,Z3306⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4596,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5537,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2490 49),Z6803,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3528,Z7365,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3577,(R Z7489 u88 88),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4737 u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5603,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),Z6834,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3764,(R Z7596 u64 64),(R u1 Z195 1)⟩,⟨Z1106,(R Z4881 u103 103),Z1106,Z1106⟩,⟨Z1951,Z5994,Z1951,Z1951⟩,⟨(R Z2782 u120 120),Z6992,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u16 Z361 16),(R Z4070 u76 76),Z7697,(R u16 Z361 16)⟩,⟨Z1321,(R (R Z5021 u76 76) u103 103),Z1321,Z1321⟩,⟨Z2133,Z6378,Z2133,Z2133⟩,⟨(R u127 Z3042 127),Z7146,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z550,Z4387,Z7803,Z550⟩,⟨(R u29 Z1468 29),Z5429,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2319 109),Z6694,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3355,(R Z7271 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R Z7510 u88 88),(R u1 Z44 1)⟩,⟨Z929,Z4775,Z929,Z929⟩,⟨Z1756,(R (R Z5664 u100 100) u103 103),Z1756,Z1756⟩,⟨(R u113 Z2558 113),Z6858,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3858,Z7625,(R u14 Z267 14)⟩,⟨(R Z1145 u88 88),(R Z4935 u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1973,Z6066,Z1973,Z1973⟩,⟨(R u56 Z2847 56),Z7022,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z392,(R Z4098 u76 76),(R Z7726 u64 64),Z392⟩,⟨Z1350,Z5213,Z1350,Z1350⟩,⟨(R u108 Z2174 108),(R Z6454 u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3175,Z7179,Z3175,Z3175⟩⟩,⟨⟨(R u16 Z570 16),Z4462,Z7834,(R u16 Z570 16)⟩,⟨(R u93 Z1496 93),(R Z5468 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6748,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3422,Z7312,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3672,Z7531,(R u1 Z91 1)⟩,⟨Z979,Z4815,Z979,Z979⟩,⟨(R Z1817 u103 103),(R Z5726 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2614 113),(R Z6889 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z308,(R Z3974 u76 76),(R (R Z7651 u64 64) u88 88),Z308⟩,⟨Z1174,(R (R Z4971 u76 76) u103 103),Z1174,Z1174⟩,⟨Z2000,Z6146,Z2000,Z2000⟩,⟨(R u113 Z2933 113),Z7063,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z455,Z4217,Z7754,Z455⟩,⟨Z1383,(R Z5250 u103 103),Z1383,Z1383⟩,⟨Z2215,Z6534,Z2215,Z2215⟩,⟨(R Z3209 u125 125),Z7222,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z724,Z4546,Z724,Z724⟩,⟨(R u93 Z1531 93),Z5514,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6770,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨Z3489,Z7345,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3716,Z7557,(R u65 Z129 65)⟩,⟨(R u84 Z1039 84),(R Z4849 u100 100),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u109 Z1905 109),(R Z5821 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2731 u125 125),Z6963,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z340,(R Z4019 u103 103),(R Z7675 u88 88),Z340⟩,⟨(R u56 Z1221 56),(R (R Z4994 u76 76) u103 103),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 Z2047 56),(R Z6231 u64 64),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2992,(R Z7106 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R Z509 u76 76),Z4326,Z7773,(R Z509 u76 76)⟩,⟨Z1414,Z5278,Z1414,Z1414⟩,⟨(R u45 Z2297 45),Z6610,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3319,Z7248,Z3319,Z3319⟩⟩,⟨⟨(R u16 Z786 16),(R Z4627 u103 103),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1593 93),(R Z5551 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2507 113),Z6810,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3536,Z7372,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3543,Z7383,(R u1 Z8 1)⟩,⟨(R u16 (R u14 Z792 14) 16),Z4656,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u16 Z1620 16),(R Z5560 u103 103),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2512 113),(R Z6819 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z159,Z3733,(R Z7566 u64 64),Z159⟩,⟨(R u29 Z1056 29),Z4854,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1931,Z5935,Z1931,Z1931⟩,⟨(R u56 Z2749 56),(R Z6973 u88 88),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z350 u103 103),Z4032,(R Z7680 u88 88),(R Z350 u103 103)⟩,⟨(R u93 Z1281 93),(R (R Z5004 u76 76) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z6262,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨Z2997,(R Z7127 u64 64),Z2997,Z2997⟩⟩,⟨⟨Z518,(R Z4338 u103 103),Z7784,Z518⟩,⟨(R u60 Z1423 60),Z5293,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2303 45),Z6654,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3326,(R Z7256 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,Z7495,(R u65 Z32 65)⟩,⟨(R Z906 u20 20),(R Z4742 u76 76),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5618,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2531 49),Z6843,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3823,(R Z7604 u64 64),(R u65 Z233 65)⟩,⟨Z1117,(R Z4922 u76 76),Z1117,Z1117⟩,⟨Z1960,Z6018,Z1960,Z1960⟩,⟨Z2787,Z7001,Z2787,Z2787⟩⟩,⟨⟨Z366,(R (R Z4082 u76 76) u100 100),(R Z7704 u64 64),Z366⟩,⟨Z1329,(R (R Z5029 u76 76) u103 103),Z1329,Z1329⟩,⟨Z2156,Z6406,Z2156,Z2156⟩,⟨(R u60 Z3056 60),(R Z7151 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z557,Z4404,Z7808,Z557⟩,⟨(R u29 Z1477 29),Z5443,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6713,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3370,Z7284,Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,Z7516,(R u65 Z65 65)⟩,⟨(R Z957 u20 20),Z4799,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1765,Z5693,Z1765,Z1765⟩,⟨(R u49 Z2587 49),Z6869,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z285,Z3863,(R Z7635 u88 88),Z285⟩,⟨Z1154,(R Z4957 u76 76),Z1154,Z1154⟩,⟨Z1982,Z6090,Z1982,Z1982⟩,⟨(R u56 Z2859 56),(R Z7030 u64 64),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4104 u76 76),Z7736,(R (R Z405 u80 80) u88 88)⟩,⟨Z1357,Z5224,Z1357,Z1357⟩,⟨Z2180,(R Z6478 u88 88),Z2180,Z2180⟩,⟨Z3183,Z7202,Z3183,Z3183⟩⟩,⟨⟨Z579,(R Z4515 u100 100),(R Z7842 u64 64),Z579⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5479,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2361 109),Z6755,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3454,(R Z7320 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3680,Z7537,(R u1 Z102 1)⟩,⟨(R u84 Z1019 84),Z4827,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1825,Z5738,Z1825,Z1825⟩,⟨(R u60 (R u56 Z2639 56) 60),Z6912,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z318,Z3984,(R Z7657 u88 88),Z318⟩,⟨(R Z1197 u88 88),(R Z4979 u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2031,Z6178,Z2031,Z2031⟩,⟨Z2952,Z7085,Z2952,Z2952⟩⟩,⟨⟨(R u14 Z471 14),Z4228,Z7759,(R u14 Z471 14)⟩,⟨Z1394,Z5259,Z1394,Z1394⟩,⟨(R u108 Z2222 108),Z6558,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7230 u88 88),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4567 u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1555 29),Z5527,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6793,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3498,Z7356,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,Z7388,(R u65 Z20 65)⟩,⟨(R u16 Z797 16),Z4676,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1645,Z5579,Z1645,Z1645⟩,⟨(R u113 Z2516 113),(R Z6825 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3739,(R (R Z7577 u64 64) u88 88),(R Z165 u20 20)⟩,⟨(R u93 Z1077 93),(R Z4863 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1943,Z5962,Z1943,Z1943⟩,⟨Z2769,(R Z6979 u88 88),Z2769,Z2769⟩⟩,⟨⟨Z354,(R Z4054 u76 76),(R (R Z7686 u64 64) u88 88),Z354⟩,⟨(R u93 Z1293 93),(R Z5010 u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,(R Z6290 u64 64),Z2083,Z2083⟩,⟨(R u60 Z3003 60),Z7132,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z525,Z4351,Z7788,Z525⟩,⟨(R u60 Z1432 60),Z5418,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2309 45),(R Z6670 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3335,Z7263,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3596,(R Z7501 u88 88),(R u1 Z37 1)⟩,⟨(R u84 Z921 84),(R Z4746 u76 76),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1723,Z5633,Z1723,Z1723⟩,⟨(R u113 Z2551 113),Z6848,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u14 Z249 14),Z3828,Z7609,(R u14 Z249 14)⟩,⟨Z1128,(R Z4926 u76 76),Z1128,Z1128⟩,⟨Z1966,Z6034,Z1966,Z1966⟩,⟨(R u127 Z2828 127),Z7007,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u16 Z370 16),(R Z4088 u76 76),Z7709,(R u16 Z370 16)⟩,⟨Z1336,(R Z5037 u76 76),Z1336,Z1336⟩,⟨Z2161,Z6426,Z2161,Z2161⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7165,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z561 u76 76),Z4434,Z7812,(R Z561 u76 76)⟩,⟨(R u93 Z1486 93),(R Z5454 u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),(R Z6730 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3378,(R Z7291 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3647,Z7523,(R u65 Z69 65)⟩,⟨Z962,(R Z4803 u100 100),Z962,Z962⟩,⟨Z1788,(R Z5711 u100 100),Z1788,Z1788⟩,⟨(R u49 Z2591 49),Z6875,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3874,(R (R Z7642 u64 64) u88 88),(R Z294 u78 78)⟩,⟨Z1161,(R Z4961 u76 76),Z1161,Z1161⟩,⟨Z1989,Z6114,Z1989,Z1989⟩,⟨(R (R u56 Z2865 56) u64 64),Z7043,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u1 Z415 1),Z4194,(R Z7740 u64 64),(R u1 Z415 1)⟩,⟨Z1368,Z5236,Z1368,Z1368⟩,⟨Z2204,Z6494,Z2204,Z2204⟩,⟨Z3198,Z7207,Z3198,Z3198⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4526,Z7846,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1507 29),Z5492,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2384 45),Z6760,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3462,Z7327,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3686,Z7542,(R u65 Z116 65)⟩,⟨(R u84 Z1029 84),Z4831,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1834,(R (R Z5762 u100 100) u103 103),Z1834,Z1834⟩,⟨(R u49 Z2682 49),Z6948,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z323,Z3994,(R Z7662 u88 88),Z323⟩,⟨Z1204,(R (R Z4983 u76 76) u103 103),Z1204,Z1204⟩,⟨Z2035,Z6198,Z2035,Z2035⟩,⟨Z2965,Z7091,Z2965,Z2965⟩⟩,⟨⟨(R u14 Z478 14),Z4246,Z7763,(R u14 Z478 14)⟩,⟨Z1407,Z5263,Z1407,Z1407⟩,⟨Z2235,Z6578,Z2235,Z2235⟩,⟨(R u127 Z3293 127),(R Z7236 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z776,(R Z4590 u103 103),Z776,Z776⟩,⟨(R u93 Z1580 93),(R Z5534 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u108 Z2473 108),Z6798,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3505,(R Z7361 u64 64),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,(R Z7394 u64 64),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4704,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5599,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),Z6830,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3759,Z7591,(R u84 Z179 84)⟩,⟨Z1095,Z4874,Z1095,Z1095⟩,⟨Z1948,(R Z5982 u88 88),Z1948,Z1948⟩,⟨Z2779,Z6984,Z2779,Z2779⟩⟩,⟨⟨(R u16 Z358 16),(R Z4064 u76 76),Z7692,(R u16 Z358 16)⟩,⟨Z1311,(R (R Z5015 u76 76) u100 100),Z1311,Z1311⟩,⟨(R u109 Z2116 109),Z6366,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3025 u63 63),Z7140,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z534,Z4378,Z7794,Z534⟩,⟨(R u84 Z1444 84),(R Z5423 u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2315 109),Z6683,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3351,Z7268,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R Z7506 u88 88),(R u1 Z41 1)⟩,⟨Z926,Z4772,Z926,Z926⟩,⟨Z1736,(R Z5655 u103 103),Z1736,Z1736⟩,⟨(R u113 Z2555 113),Z6854,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3832,(R Z7622 u64 64),(R u14 Z262 14)⟩,⟨(R Z1142 u88 88),(R Z4930 u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1970,(R Z6054 u88 88),Z1970,Z1970⟩,⟨(R u56 Z2843 56),Z7012,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z380,(R Z4094 u76 76),(R Z7722 u64 64),Z380⟩,⟨Z1347,(R Z5049 u76 76),Z1347,Z1347⟩,⟨(R u108 Z2166 108),Z6442,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7174,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u16 Z566 16),Z4450,(R Z7816 u64 64),(R u16 Z566 16)⟩,⟨(R u93 Z1491 93),Z5462,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6740,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3405,Z7309,Z3405,Z3405⟩⟩⟩,⟨⟨⟨Z88,Z3654,Z7528,Z88⟩,⟨(R u84 Z970 84),Z4807,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5720,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2605 113),(R Z6880 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3878,(R Z7647 u88 88),(R Z298 u78 78)⟩,⟨Z1171,(R Z4968 u76 76),Z1171,Z1171⟩,⟨Z1996,Z6130,Z1996,Z1996⟩,⟨(R u113 Z2921 113),Z7055,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4210,Z7745,(R u65 Z441 65)⟩,⟨Z1377,Z5242,Z1377,Z1377⟩,⟨(R Z2212 u44 44),Z6518,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3206 u125 125),(R Z7214 u64 64),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z4534,(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨(R u93 Z1527 93),Z5510,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2409 109),(R Z6767 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3469,(R Z7337 u88 88),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3710,Z7552,(R u65 Z126 65)⟩,⟨(R (R u84 Z1036 84) u88 88),Z4838,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1871,(R Z5791 u103 103),Z1871,Z1871⟩,⟨(R u113 Z2719 113),Z6954,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z331,Z4008,(R (R Z7666 u64 64) u88 88),Z331⟩,⟨Z1215,(R Z4991 u76 76),Z1215,Z1215⟩,⟨(R u56 Z2042 56),Z6218,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2989,Z7097,Z2989,Z2989⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4316,Z7770,(R (R Z506 u76 76) u78 78)⟩,⟨Z1411,(R Z5272 u100 100),Z1411,Z1411⟩,⟨(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),Z6594,(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124)⟩,⟨(R (R Z3316 u120 120) u124 124),Z7243,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z4603,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u93 Z1590 93),Z5540,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2497 49),(R Z6805 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3531,Z7368,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3578,Z7490,(R u65 Z28 65)⟩,⟨Z883,(R Z4738 u76 76),Z883,Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5606,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),(R Z6838 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z218 u13 13),Z3765,Z7597,(R Z218 u13 13)⟩,⟨Z1107,Z4887,Z1107,Z1107⟩,⟨Z1953,Z5998,Z1953,Z1953⟩,⟨(R Z2783 u120 120),Z6993,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u16 Z362 16),(R Z4074 u76 76),Z7699,(R u16 Z362 16)⟩,⟨Z1322,(R Z5022 u76 76),Z1322,Z1322⟩,⟨Z2136,Z6382,Z2136,Z2136⟩,⟨(R u127 Z3043 127),Z7147,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z551,Z4388,Z7804,Z551⟩,⟨(R u29 Z1469 29),Z5434,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2321 109),(R Z6698 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3357,Z7278,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,(R (R Z7511 u64 64) u88 88),(R u1 Z45 1)⟩,⟨Z934,(R Z4776 u103 103),Z934,Z934⟩,⟨(R Z1759 u100 100),(R Z5667 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2575,Z6859,Z2575,Z2575⟩⟩,⟨⟨Z270,Z3859,(R Z7626 u64 64),Z270⟩,⟨Z1146,(R Z4952 u76 76),Z1146,Z1146⟩,⟨Z1974,Z6070,Z1974,Z1974⟩,⟨(R u56 Z2850 56),(R Z7026 u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4099 u76 76),(R Z7729 u64 64),(R (R Z400 u80 80) u88 88)⟩,⟨Z1353,(R Z5214 u103 103),Z1353,Z1353⟩,⟨(R u108 Z2175 108),(R Z6458 u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3179 u64 64),Z7180,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u16 Z571 16),Z4470,Z7835,(R u16 Z571 16)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5473 u103 103),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2356 109),Z6750,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3427,Z7314,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3674,Z7533,(R u1 Z92 1)⟩,⟨Z980,(R Z4816 u100 100),Z980,Z980⟩,⟨Z1819,(R Z5727 u103 103),Z1819,Z1819⟩,⟨(R u113 Z2615 113),Z6893,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z310,(R Z3975 u76 76),(R Z7652 u88 88),Z310⟩,⟨Z1190,(R Z4972 u76 76),Z1190,Z1190⟩,⟨Z2001,Z6150,Z2001,Z2001⟩,⟨(R u113 Z2934 113),Z7064,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z459,Z4219,Z7755,Z459⟩,⟨Z1389,Z5251,Z1389,Z1389⟩,⟨(R u108 Z2217 108),Z6538,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3242 127),(R Z7226 u64 64),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4553 u100 100),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1533 93),Z5516,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2421 109),Z6771,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3491,Z7347,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3718,Z7559,(R u65 Z130 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z4850,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u109 Z1906 109),(R Z5830 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,Z6968,Z2734,Z2734⟩⟩,⟨⟨Z343,(R Z4020 u103 103),(R Z7676 u88 88),Z343⟩,⟨(R Z1222 u20 20),(R Z4997 u76 76),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u56 Z2049 56),Z6238,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R Z2993 u124 124),(R Z7109 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z510 u78 78),Z4328,Z7774,(R Z510 u78 78)⟩,⟨Z1416,Z5283,Z1416,Z1416⟩,⟨(R u45 Z2298 45),Z6614,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3320,Z7249,Z3320,Z3320⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R Z4631 u103 103),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5552,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2508 113),Z6813,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3538,Z7373,Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3545,Z7385,(R u1 Z12 1)⟩,⟨(R u16 (R u14 Z793 14) 16),Z4666,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u16 Z1623 16),(R Z5561 u103 103),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2513 113),(R Z6820 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3735,(R Z7567 u88 88),(R Z162 u20 20)⟩,⟨(R u29 Z1057 29),Z4857,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1936,Z5939,Z1936,Z1936⟩,⟨(R u56 Z2750 56),(R Z6974 u88 88),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z351 u103 103),Z4042,(R (R Z7681 u64 64) u88 88),(R Z351 u103 103)⟩,⟨(R u93 Z1286 93),(R Z5005 u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2080 u103 103) u120 120),Z6270,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R Z2998 u124 124),Z7128,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z519,(R Z4340 u103 103),Z7785,Z519⟩,⟨Z1425,Z5296,Z1425,Z1425⟩,⟨(R u45 Z2304 45),Z6658,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3328,Z7257,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,Z7496,(R u65 Z34 65)⟩,⟨(R Z907 u20 20),(R (R Z4743 u76 76) u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5620,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2532 49),Z6844,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3824,Z7606,(R u65 Z239 65)⟩,⟨Z1118,(R Z4923 u76 76),Z1118,Z1118⟩,⟨Z1961,Z6022,Z1961,Z1961⟩,⟨(R u56 Z2797 56),Z7003,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z4083 u76 76) u100 100),Z7706,(R u16 Z367 16)⟩,⟨Z1330,(R (R Z5030 u76 76) u103 103),Z1330,Z1330⟩,⟨(R Z2157 u44 44),Z6410,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u60 Z3061 60),Z7158,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z558,Z4422,Z7809,Z558⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5445,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2329,(R Z6719 u88 88),Z2329,Z2329⟩,⟨Z3372,Z7285,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3642,Z7517,(R u65 Z66 65)⟩,⟨(R Z958 u20 20),Z4800,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1770,Z5700,Z1770,Z1770⟩,⟨(R u49 Z2588 49),Z6872,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z286,Z3866,(R Z7638 u88 88),Z286⟩,⟨Z1155,(R (R Z4958 u76 76) u103 103),Z1155,Z1155⟩,⟨Z1983,Z6094,Z1983,Z1983⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7033 u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z406,(R Z4114 u76 76),Z7737,Z406⟩,⟨Z1358,(R Z5227 u103 103),Z1358,Z1358⟩,⟨Z2182,(R Z6482 u88 88),Z2182,Z2182⟩,⟨Z3195,(R Z7203 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u16 Z582 16),(R Z4516 u100 100),Z7843,(R u16 Z582 16)⟩,⟨(R u29 Z1504 29),(R Z5483 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2363 109),Z6756,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3455,Z7322,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3682,(R Z7538 u64 64),(R u1 Z103 1)⟩,⟨(R u84 Z1023 84),(R Z4828 u100 100),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1828,Z5741,Z1828,Z1828⟩,⟨(R u60 (R u56 Z2645 56) 60),Z6914,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z319,Z3990,(R Z7658 u88 88),Z319⟩,⟨(R Z1198 u88 88),(R Z4980 u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2032,Z6182,Z2032,Z2032⟩,⟨(R u60 Z2958 60),Z7086,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u14 Z472 14),Z4231,Z7760,(R u14 Z472 14)⟩,⟨Z1396,(R Z5260 u103 103),Z1396,Z1396⟩,⟨(R u108 Z2223 108),Z6562,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7232 u88 88),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4569 u100 100),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1564 29),Z5530,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u108 Z2466 108),(R Z6794 u88 88),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3500,Z7357,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,Z7389,(R u65 Z21 65)⟩,⟨(R u16 Z802 16),Z4687,(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5587,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2517 113),(R Z6826 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3741,Z7580,(R Z166 u20 20)⟩,⟨(R u93 Z1082 93),(R Z4866 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1945,Z5966,Z1945,Z1945⟩,⟨Z2770,(R Z6980 u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u16 Z355 16),(R Z4055 u76 76),Z7688,(R u16 Z355 16)⟩,⟨Z1304,(R (R Z5012 u76 76) u100 100),Z1304,Z1304⟩,⟨(R u45 Z2084 45),Z6350,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3007 60),Z7133,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z528,Z4352,Z7789,Z528⟩,⟨(R Z1434 u20 20),Z5419,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6674,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3337,(R Z7264 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R Z7502 u88 88),(R u1 Z38 1)⟩,⟨(R u84 Z922 84),(R Z4749 u76 76),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1733,Z5636,Z1733,Z1733⟩,⟨(R u113 Z2552 113),Z6850,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3829,Z7610,(R u14 Z255 14)⟩,⟨Z1139,(R (R Z4927 u76 76) u100 100),Z1139,Z1139⟩,⟨Z1967,Z6038,Z1967,Z1967⟩,⟨(R u127 Z2831 127),(R Z7008 u64 64),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u16 Z371 16),(R (R Z4090 u76 76) u103 103),Z7710,(R u16 Z371 16)⟩,⟨Z1341,(R Z5040 u76 76),Z1341,Z1341⟩,⟨(R Z2162 u44 44),Z6430,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7166 u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z562 u76 76),Z4436,Z7813,(R Z562 u76 76)⟩,⟨(R u93 Z1487 93),Z5455,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6734,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3382,(R Z7292 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3649,Z7525,(R u65 Z70 65)⟩,⟨(R u84 Z967 84),Z4804,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1789,(R Z5712 u100 100),Z1789,Z1789⟩,⟨(R u113 Z2602 113),Z6876,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3875,(R Z7643 u88 88),(R Z295 u78 78)⟩,⟨Z1165,(R Z4964 u76 76),Z1165,Z1165⟩,⟨Z1990,Z6118,Z1990,Z1990⟩,⟨(R (R u56 Z2866 56) u64 64),Z7045,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R Z429 u13 13),Z4196,Z7742,(R Z429 u13 13)⟩,⟨Z1369,(R Z5237 u100 100),Z1369,Z1369⟩,⟨Z2209,Z6498,Z2209,Z2209⟩,⟨Z3199,Z7209,Z3199,Z3199⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4528,(R Z7847 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5494,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2393 45),(R Z6763 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3463,(R Z7332 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3688,Z7543,(R u65 Z117 65)⟩,⟨(R u84 Z1030 84),Z4832,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1837,(R (R Z5763 u100 100) u103 103),Z1837,Z1837⟩,⟨(R u113 Z2708 113),Z6949,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z325,Z3996,(R Z7663 u88 88),Z325⟩,⟨(R u56 Z1205 56),(R Z4984 u76 76),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u56 Z2036 56),Z6202,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2978,Z7092,Z2978,Z2978⟩⟩,⟨⟨Z483,Z4247,(R Z7765 u64 64),Z483⟩,⟨Z1408,Z5266,Z1408,Z1408⟩,⟨Z2241,Z6582,Z2241,Z2241⟩,⟨(R u127 Z3294 127),(R (R Z7237 u64 64) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R Z4591 u103 103),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u93 Z1581 93),Z5535,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u108 Z2478 108),Z6801,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3506,Z7362,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,(R Z7396 u64 64),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4734 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5600 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2522,Z6831,Z2522,Z2522⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3762,Z7592,(R (R Z189 u76 76) u100 100)⟩,⟨Z1096,(R Z4876 u103 103),Z1096,Z1096⟩,⟨Z1949,Z5986,Z1949,Z1949⟩,⟨Z2780,Z6986,Z2780,Z2780⟩⟩,⟨⟨Z359,(R Z4065 u76 76),Z7693,Z359⟩,⟨Z1315,(R (R Z5016 u76 76) u100 100),Z1315,Z1315⟩,⟨(R u109 Z2121 109),Z6370,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 Z3037 127),Z7143,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z536,(R Z4382 u100 100),(R Z7795 u64 64),Z536⟩,⟨(R u84 Z1450 84),Z5424,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2317 109),(R Z6686 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3352,Z7269,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,(R Z7507 u88 88),(R u1 Z42 1)⟩,⟨Z927,Z4773,Z927,Z927⟩,⟨Z1737,Z5658,Z1737,Z1737⟩,⟨(R u113 Z2556 113),(R Z6855 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z263,Z3854,Z7623,Z263⟩,⟨(R Z1143 u88 88),(R Z4931 u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1971,Z6058,Z1971,Z1971⟩,⟨(R u56 Z2844 56),Z7014,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z383,(R Z4095 u76 76),Z7723,Z383⟩,⟨Z1348,Z5209,Z1348,Z1348⟩,⟨Z2170,(R Z6446 u64 64),Z2170,Z2170⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7177,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z567,Z4451,(R Z7817 u64 64),Z567⟩,⟨(R u93 Z1493 93),(R Z5464 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),Z6743,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3413,Z7310,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3656,Z7529,(R u1 Z89 1)⟩,⟨(R u84 Z971 84),Z4808,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5723,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2612 113),(R Z6882 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3879,(R Z7648 u88 88),(R Z299 u78 78)⟩,⟨Z1172,(R (R Z4969 u76 76) u100 100),Z1172,Z1172⟩,⟨Z1998,Z6134,Z1998,Z1998⟩,⟨(R u113 Z2927 113),Z7058,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4211,Z7746,(R u65 Z446 65)⟩,⟨Z1380,Z5245,Z1380,Z1380⟩,⟨(R Z2213 u44 44),Z6526,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z3207 u125 125),(R Z7215 u88 88),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R u16 (R u14 Z686 14) 16),Z4535,(R u16 (R u14 Z686 14) 16),(R u16 (R u14 Z686 14) 16)⟩,⟨(R u93 Z1528 93),Z5512,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6768,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3471,(R Z7341 u88 88),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3712,Z7554,(R u65 Z127 65)⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z4839 u100 100),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u45 Z1873 45),(R Z5794 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2720 113),Z6956,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z332,Z4015,(R Z7673 u88 88),Z332⟩,⟨(R u56 Z1216 56),(R (R Z4992 u76 76) u100 100),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2044 56),Z6222,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2990,Z7099,Z2990,Z2990⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4318,Z7771,(R (R Z507 u76 76) u78 78)⟩,⟨Z1412,(R Z5275 u100 100),Z1412,Z1412⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R Z6598 u64 64),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124)⟩,⟨Z3317,Z7244,Z3317,Z3317⟩⟩,⟨⟨(R u16 Z783 16),Z4604,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1591 93),(R (R Z5543 u100 100) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2505 49),(R Z6806 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3533,(R Z7369 u64 64),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3579,Z7491,(R u65 Z29 65)⟩,⟨Z900,(R Z4739 u76 76),Z900,Z900⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5608 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2528 49),Z6839,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3767,Z7600,(R u65 Z221 65)⟩,⟨Z1108,Z4889,Z1108,Z1108⟩,⟨Z1954,Z6006,Z1954,Z1954⟩,⟨(R Z2784 u120 120),Z6995,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z363,(R Z4078 u76 76),Z7700,Z363⟩,⟨Z1323,(R Z5023 u76 76),Z1323,Z1323⟩,⟨Z2144,Z6386,Z2144,Z2144⟩,⟨(R u127 Z3044 127),Z7148,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z554,(R Z4390 u103 103),Z7805,Z554⟩,⟨(R u29 Z1470 29),Z5436,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2322 109),Z6702,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3359,Z7280,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,Z7512,(R u65 Z62 65)⟩,⟨Z936,Z4777,Z936,Z936⟩,⟨(R Z1760 u100 100),Z5675,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2576 49),Z6860,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z276,Z3860,(R Z7629 u64 64),Z276⟩,⟨(R Z1147 u88 88),(R Z4953 u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1975,Z6078,Z1975,Z1975⟩,⟨(R u56 Z2852 56),Z7027,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4100 u76 76),(R Z7731 u64 64),(R Z402 u88 88)⟩,⟨Z1354,Z5215,Z1354,Z1354⟩,⟨(R u108 Z2176 108),(R Z6462 u88 88),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3180 u64 64),Z7182,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z573,Z4494,(R Z7836 u64 64),Z573⟩,⟨Z1500,Z5474,Z1500,Z1500⟩,⟨(R u109 Z2357 109),Z6751,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3434,Z7315,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3675,Z7534,(R u1 Z99 1)⟩,⟨Z988,Z4817,Z988,Z988⟩,⟨Z1821,(R Z5730 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2616 113),Z6898,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z314,(R Z3976 u76 76),(R Z7654 u88 88),Z314⟩,⟨Z1193,(R Z4973 u76 76),Z1193,Z1193⟩,⟨Z2002,Z6154,Z2002,Z2002⟩,⟨(R u113 Z2939 113),Z7082,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u14 Z460 14),Z4220,Z7756,(R u14 Z460 14)⟩,⟨Z1390,Z5253,Z1390,Z1390⟩,⟨(R u108 Z2218 108),Z6546,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3245 127),(R Z7227 u88 88),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R Z750 u13 13),(R Z4556 u100 100),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1535 93),Z5521,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6773,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,⟨Z3493,(R Z7352 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z139,Z3719,(R Z7560 u64 64),Z139⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z4851 u103 103),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u109 Z1917 109),Z5845,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2737 56),(R Z6970 u64 64),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z347,Z4024,(R (R Z7677 u64 64) u88 88),Z347⟩,⟨Z1254,(R Z5000 u76 76),Z1254,Z1254⟩,⟨(R u56 Z2050 56),(R Z6246 u88 88),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R Z2994 u124 124),(R Z7110 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4332 u100 100),(R Z7775 u64 64),(R (R Z511 u76 76) u78 78)⟩,⟨(R u60 Z1417 60),(R Z5285 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2299 45),Z6618,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3321,Z7251,Z3321,Z3321⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R Z4632 u103 103),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5553,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2509 113),Z6815,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3539,Z7374,Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3546,Z7386,(R u1 Z18 1)⟩,⟨(R u16 Z795 16),Z4668,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R Z1628 u64 64),(R Z5564 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2514 113),(R Z6821 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z163,Z3737,(R Z7570 u88 88),Z163⟩,⟨(R u93 Z1070 93),(R Z4859 u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1937,Z5954,Z1937,Z1937⟩,⟨Z2754,(R Z6976 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R Z352 u103 103),Z4043,(R Z7683 u88 88),(R Z352 u103 103)⟩,⟨(R u93 Z1287 93),(R Z5006 u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z6274,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨Z2999,Z7129,Z2999,Z2999⟩⟩,⟨⟨Z522,Z4344,(R Z7786 u64 64),Z522⟩,⟨(R u60 Z1426 60),Z5298,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2306 45),Z6662,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3331,Z7259,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z35,Z3594,Z7498,Z35⟩,⟨Z908,(R Z4744 u76 76),Z908,Z908⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5623,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),Z6845,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z244,Z3826,Z7607,Z244⟩,⟨Z1119,(R Z4924 u76 76),Z1119,Z1119⟩,⟨Z1962,(R Z6026 u64 64),Z1962,Z1962⟩,⟨Z2803,Z7004,Z2803,Z2803⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z4084 u76 76) u100 100),Z7707,(R u16 Z368 16)⟩,⟨Z1333,(R (R Z5031 u76 76) u103 103),Z1333,Z1333⟩,⟨(R Z2158 u44 44),Z6414,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u60 Z3067 60),(R Z7162 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z559 u76 76),Z4426,Z7810,(R Z559 u76 76)⟩,⟨(R u93 Z1484 93),Z5449,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2330 45),Z6723,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3373,(R Z7286 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3644,(R Z7521 u64 64),(R u65 Z67 65)⟩,⟨(R Z959 u20 20),Z4801,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1771,(R Z5708 u100 100),Z1771,Z1771⟩,⟨(R u49 Z2589 49),(R Z6873 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z289,Z3868,(R Z7640 u88 88),Z289⟩,⟨Z1158,(R Z4959 u76 76),Z1158,Z1158⟩,⟨Z1984,(R Z6098 u64 64),Z1984,Z1984⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7035 u64 64),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4115 u76 76),Z7738,(R u1 Z408 1)⟩,⟨Z1359,Z5228,Z1359,Z1359⟩,⟨Z2187,(R Z6486 u88 88),Z2187,Z2187⟩,⟨Z3196,Z7205,Z3196,Z3196⟩⟩,⟨⟨(R Z589 u44 44),(R Z4523 u103 103),Z7844,(R Z589 u44 44)⟩,⟨(R u29 Z1505 29),(R Z5486 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2381 u78 78),Z6758,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3456,Z7323,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3683,Z7540,(R u1 Z104 1)⟩,⟨(R u84 Z1024 84),Z4829,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1830,Z5745,Z1830,Z1830⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R Z6916 u64 64),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z320,Z3991,(R (R Z7659 u64 64) u88 88),Z320⟩,⟨(R Z1199 u88 88),(R (R Z4981 u76 76) u100 100),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u56 Z2033 56),(R Z6186 u88 88),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u60 Z2959 60),Z7087,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z475,Z4235,Z7761,Z475⟩,⟨Z1402,Z5261,Z1402,Z1402⟩,⟨(R u108 Z2224 108),(R Z6566 u64 64),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7233 u88 88),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4571 u100 100),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1565 29),(R Z5532 u100 100),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u108 Z2467 108),Z6795,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3501,Z7359,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,Z7390,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4702,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1654 u88 88),Z5593,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2518 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3756,(R Z7587 u64 64),(R Z167 u20 20)⟩,⟨(R u93 Z1083 93),(R Z4868 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1946,Z5974,Z1946,Z1946⟩,⟨Z2777,(R (R Z6981 u64 64) u88 88),Z2777,Z2777⟩⟩,⟨⟨Z356,(R Z4056 u76 76),Z7689,Z356⟩,⟨Z1307,(R (R (R Z5013 u76 76) u100 100) u103 103),Z1307,Z1307⟩,⟨(R u109 Z2110 109),(R Z6354 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z3009 60),Z7137,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z531,Z4362,(R Z7790 u64 64),Z531⟩,⟨Z1440,(R Z5421 u100 100),Z1440,Z1440⟩,⟨(R u109 Z2313 109),Z6678,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3339,Z7266,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R Z7503 u88 88),(R u1 Z39 1)⟩,⟨(R u84 Z923 84),Z4769,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1734,Z5645,Z1734,Z1734⟩,⟨(R u113 Z2553 113),Z6851,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3830,(R Z7611 u64 64),(R u14 Z256 14)⟩,⟨Z1140,(R Z4928 u76 76),Z1140,Z1140⟩,⟨Z1968,Z6046,Z1968,Z1968⟩,⟨(R (R Z2836 u103 103) u120 120),Z7010,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z372,(R (R Z4091 u76 76) u103 103),(R Z7711 u64 64),Z372⟩,⟨Z1342,(R Z5042 u76 76),Z1342,Z1342⟩,⟨(R u108 Z2164 108),Z6434,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7168,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4438 u103 103),(R Z7814 u64 64),(R Z563 u76 76)⟩,⟨(R u93 Z1489 93),(R Z5456 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2334 45),Z6735,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3385,Z7307,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3651,Z7526,(R u65 Z71 65)⟩,⟨(R u84 Z968 84),(R Z4805 u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1791,(R Z5715 u100 100),Z1791,Z1791⟩,⟨(R u113 Z2603 113),(R Z6877 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z296,Z3876,(R Z7644 u88 88),Z296⟩,⟨Z1167,(R Z4966 u76 76),Z1167,Z1167⟩,⟨Z1994,(R Z6122 u88 88),Z1994,Z1994⟩,⟨Z2893,(R Z7052 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z434 65),Z4200,Z7743,(R u65 Z434 65)⟩,⟨Z1370,(R Z5239 u103 103),Z1370,Z1370⟩,⟨(R Z2210 u44 44),Z6502,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3202,Z7210,Z3202,Z3202⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4531,(R Z7848 u64 64),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u29 Z1509 29),Z5497,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2395 45),Z6765,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3464,(R Z7333 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3707,Z7544,(R u65 Z118 65)⟩,⟨(R u84 Z1031 84),Z4833,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1839 u44 44),(R Z5774 u100 100),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2713 113),Z6950,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z328,Z3998,(R Z7664 u88 88),Z328⟩,⟨(R u56 Z1210 56),(R Z4986 u76 76),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u56 Z2038 56),Z6210,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2979,Z7093,Z2979,Z2979⟩⟩,⟨⟨Z495,Z4248,(R Z7767 u64 64),Z495⟩,⟨Z1409,(R (R Z5269 u100 100) u103 103),Z1409,Z1409⟩,⟨(R u108 Z2269 108),Z6586,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3300 127),Z7240,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R Z4592 u103 103),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨(R u93 Z1582 93),Z5536,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2485 u80 80),Z6802,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3527,Z7364,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R Z7397 u64 64),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4736 u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5601,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),Z6833,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z194,Z3763,Z7593,Z194⟩,⟨Z1101,(R Z4878 u103 103),Z1101,Z1101⟩,⟨Z1950,Z5990,Z1950,Z1950⟩,⟨(R Z2781 u120 120),Z6987,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z360,(R Z4066 u76 76),(R Z7696 u64 64),Z360⟩,⟨Z1316,(R (R Z5019 u76 76) u100 100),Z1316,Z1316⟩,⟨(R u109 Z2122 109),Z6371,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 Z3038 127),(R Z7144 u64 64),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z538,(R Z4384 u100 100),(R Z7796 u64 64),Z538⟩,⟨(R (R Z1462 u76 76) u124 124),Z5426,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2318 109),Z6690,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3353,Z7270,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R Z7509 u88 88),(R u1 Z43 1)⟩,⟨Z928,(R Z4774 u100 100),Z928,Z928⟩,⟨Z1755,Z5661,Z1755,Z1755⟩,⟨(R u113 Z2557 113),Z6857,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u14 Z264 14),Z3855,Z7624,(R u14 Z264 14)⟩,⟨(R Z1144 u88 88),(R Z4932 u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1972,Z6062,Z1972,Z1972⟩,⟨(R u56 Z2846 56),(R Z7015 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z386,(R Z4096 u76 76),Z7725,Z386⟩,⟨Z1349,Z5210,Z1349,Z1349⟩,⟨Z2171,(R Z6450 u88 88),Z2171,Z2171⟩,⟨Z3158,Z7178,Z3158,Z3158⟩⟩,⟨⟨Z568,Z4452,Z7833,Z568⟩,⟨(R u93 Z1494 93),(R Z5466 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6747 u64 64),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3417,Z7311,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3671,(R Z7530 u64 64),(R u1 Z90 1)⟩,⟨(R u84 Z972 84),Z4811,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1815 u100 100),(R Z5725 u103 103),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2613 113),(R Z6883 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z300,Z3881,(R Z7649 u88 88),Z300⟩,⟨Z1173,(R Z4970 u76 76),Z1173,Z1173⟩,⟨Z1999,Z6138,Z1999,Z1999⟩,⟨(R u113 Z2928 113),Z7060,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4212,(R Z7747 u64 64),(R u65 Z447 65)⟩,⟨Z1381,(R Z5248 u100 100),Z1381,Z1381⟩,⟨(R Z2214 u44 44),(R Z6530 u64 64),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3208 u125 125),Z7219,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4536,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1530 93),(R Z5513 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2412 109),Z6769,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3488,(R (R Z7342 u64 64) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3715,(R Z7556 u64 64),(R u65 Z128 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4844,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u45 Z1886 45),Z5809,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2726 113),(R Z6958 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z334,Z4016,(R Z7674 u88 88),Z334⟩,⟨(R u56 Z1217 56),(R Z4993 u76 76),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u56 Z2046 56),(R Z6230 u64 64),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2991,Z7102,Z2991,Z2991⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4322,Z7772,(R (R Z508 u76 76) u78 78)⟩,⟨Z1413,(R Z5277 u103 103),Z1413,Z1413⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),Z6606,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124)⟩,⟨Z3318,Z7245,Z3318,Z3318⟩⟩,⟨⟨(R u16 Z784 16),Z4616,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5546 u100 100),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2506 113),Z6809,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3534,Z7371,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3581,Z7492,(R u65 Z30 65)⟩,⟨(R Z904 u20 20),(R Z4740 u76 76),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5612 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2529 49),Z6840,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3773,Z7601,(R u65 Z227 65)⟩,⟨Z1111,Z4892,Z1111,Z1111⟩,⟨Z1956,Z6010,Z1956,Z1956⟩,⟨Z2785,Z6996,Z2785,Z2785⟩⟩,⟨⟨(R u16 Z364 16),(R Z4079 u76 76),Z7701,(R u16 Z364 16)⟩,⟨Z1327,(R Z5024 u76 76),Z1327,Z1327⟩,⟨Z2145,Z6390,Z2145,Z2145⟩,⟨(R Z3049 u124 124),Z7149,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z555,(R Z4392 u103 103),Z7806,Z555⟩,⟨(R u29 Z1473 29),Z5438,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2324 109),(R Z6706 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3366,Z7281,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,Z7513,(R u65 Z63 65)⟩,⟨Z953,Z4778,Z953,Z953⟩,⟨(R Z1761 u100 100),(R Z5681 u103 103),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2578 49),Z6861,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z277,Z3861,(R Z7633 u88 88),Z277⟩,⟨Z1148,(R Z4955 u76 76),Z1148,Z1148⟩,⟨Z1976,Z6082,Z1976,Z1976⟩,⟨(R u56 Z2853 56),Z7028,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4102 u76 76),Z7733,(R (R Z403 u80 80) u88 88)⟩,⟨Z1355,Z5217,Z1355,Z1355⟩,⟨(R u108 Z2177 108),(R Z6470 u88 88),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3181 u64 64),Z7183,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u16 Z576 16),Z4495,(R Z7839 u64 64),(R u16 Z576 16)⟩,⟨(R u29 Z1501 29),Z5475,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2358 109),Z6753,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3437,Z7317,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3677,Z7535,(R u1 Z100 1)⟩,⟨(R u84 Z1017 84),(R Z4818 u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1822,Z5733,Z1822,Z1822⟩,⟨(R u113 Z2617 113),(R Z6900 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z315,Z3982,(R Z7655 u88 88),Z315⟩,⟨(R Z1195 u88 88),(R Z4974 u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2003,Z6158,Z2003,Z2003⟩,⟨(R Z2942 u125 125),(R Z7083 u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4223 u103 103),Z7757,(R u14 Z465 14)⟩,⟨Z1392,Z5256,Z1392,Z1392⟩,⟨(R u108 Z2219 108),Z6550,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3246 127),(R Z7228 u88 88),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z767,(R (R Z4559 u100 100) u103 103),Z767,Z767⟩,⟨(R Z1552 u78 78),(R Z5524 u103 103),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2435,Z6774,Z2435,Z2435⟩,⟨Z3495,Z7353,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3721,(R Z7563 u64 64),Z141⟩,⟨Z1042,Z4852,Z1042,Z1042⟩,⟨(R Z1920 u103 103),Z5855,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2738 56),(R Z6971 u88 88),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R Z348 u103 103),Z4030,(R Z7678 u88 88),(R Z348 u103 103)⟩,⟨(R u29 Z1255 29),(R (R Z5002 u76 76) u100 100),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2071,Z6254,Z2071,Z2071⟩,⟨(R Z2995 u124 124),(R (R Z7117 u64 64) u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z512,Z4334,Z7782,Z512⟩,⟨Z1419,(R Z5286 u103 103),Z1419,Z1419⟩,⟨(R u45 Z2300 45),Z6622,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3324,Z7252,Z3324,Z3324⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R Z4643 u103 103),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1606,Z5557,Z1606,Z1606⟩,⟨(R u113 Z2510 113),(R Z6817 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3540,Z7375,Z3540,Z3540⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37664 ok37664)
