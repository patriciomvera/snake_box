import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s35186 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 140749300875302) (lf 57349)) (node (lf 22542605918217) (lf 963886879429279828) (lf 22542605918217) (lf 22542605918217)) (node (lf 17114325167) (lf 8265105225299742343240) (lf 17114325167) (lf 17114325167)) (node (lf 141302345474257) (lf 8707800026287440527368) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 13490004103) (lf 3342697) (lf 8560226100085774745656) (lf 13490004103)) (node (lf 130304007577765) (lf 7896107269240841109532) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874311) (lf 1130531059751780372) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 675621310113693716) (lf 16577847527) (lf 16577847527))) (node (node (lf 14161207443) (lf 1008892084880957468) (lf 14161207443) (lf 14161207443)) (node (lf 64325524299813) (lf 7896017206044386557996) (lf 64325524299813) (lf 64325524299813)) (node (lf 12322920488879407054918) (lf 138004682637422) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 202317522370664) (lf 1153035863883120662) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 120958896808084) (lf 900827139937992756) (lf 120958896808084) (lf 120958896808084)) (node (lf 101717107974313) (lf 7527091336166825705524) (lf 101717107974313) (lf 101717107974313)) (node (lf 1108007568553853078) (lf 8707529810309797806088) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 208914457788476) (lf 1099008059235991584) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 1204363) (lf 3547567) (lf 8781713119864653971494) (lf 1204363)) (node (lf 97318121824393) (lf 1144037463741677664) (lf 97318121824393) (lf 97318121824393)) (node (lf 9445602264933595545776) (lf 138005084799003) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1990885) (lf 936825693675978764) (lf 1990885) (lf 1990885))) (node (node (lf 11610988683) (lf 3252619) (lf 9076689904751377694788) (lf 11610988683)) (node (lf 11142112669538808283150) (lf 7379472340983537303592) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128106595147973) (lf 137999715434528) (lf 128106595147973) (lf 128106595147973)) (node (lf 1049465172316979368) (lf 792724803814735892) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 954848892909928580) (lf 918826693899681832) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 134702322458773) (lf 8265042159511796252716) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027432137) (lf 1130517868833275972) (lf 14027432137) (lf 14027432137)) (node (lf 13724904574675183108148) (lf 828753594659684384) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 352291) (lf 1008906378532118582) (lf 352291) (lf 352291)) (node (lf 516123) (lf 7822338320538517733428) (lf 516123) (lf 516123)) (node (lf 778315) (lf 936823494652723208) (lf 778315) (lf 778315)) (node (lf 141304358772929) (lf 828759099465728036) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 9463472261) (lf 3408207) (lf 1044942877501489220) (lf 9463472261)) (node (lf 8560118009301034123428) (lf 7895981168451274506268) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 97926681079912863791333380) (lf 1130533257969762312) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 8781713105571002810380) (lf 7047258181) (lf 7047258181))) (node (node (lf 3154239495) (lf 3408255) (lf 8707908146763358076998) (lf 3154239495)) (node (lf 8781442908838841073806) (lf 7379517376979811090472) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 630859) (lf 1130494776941264932) (lf 630859) (lf 630859)) (node (lf 7315497005) (lf 7674737328758622568468) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214780937) (lf 864785690951942188) (lf 2214780937) (lf 2214780937)) (node (lf 93696104703966975552176150) (lf 7896017207143898185774) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 7852433429) (lf 1071971067906097179) (lf 7852433429) (lf 7852433429)) (node (lf 16577880247) (lf 17181311008) (lf 16577880247) (lf 16577880247))) (node (node (lf 125905692598437) (lf 1008911876090257472) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362575925) (lf 7822320307239519846454) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 6789149491433807593480) (lf 6510321741) (lf 6510321741)) (node (lf 3326217) (lf 8781532974780047196196) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617434119) (lf 3539291) (lf 1071986465498316908) (lf 2617434119)) (node (lf 15771984011) (lf 8264952078723155656732) (lf 15771984011) (lf 15771984011)) (node (lf 5839069255) (lf 138000521609230) (lf 5839069255) (lf 5839069255)) (node (lf 16443547813) (lf 7674584203072756809742) (lf 16443547813) (lf 16443547813))) (node (node (lf 14026907785) (lf 864780749122306076) (lf 9076861061328427384936) (lf 14026907785)) (node (lf 3691421747) (lf 9371900844932887904296) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323589) (lf 1130511269750145062) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735087) (lf 7305649325995941199894) (lf 8523735087) (lf 8523735087))) (node (node (lf 10330428900450144256008) (lf 864786796906020910) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 9076653869361651925142) (lf 7822320302841473335342) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376054855) (lf 140753461166107) (lf 6376054855) (lf 6376054855)) (node (lf 16577798329) (lf 140750642249760) (lf 16577798329) (lf 16577798329))) (node (node (lf 88859811084653856798556166) (lf 1008916280780783688) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 864795044384964764) (lf 7822338327135587500096) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6510338135) (lf 8560117987306438590472) (lf 6510338135) (lf 6510338135)) (node (lf 3162407) (lf 1153049058962374692) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155659) (lf 3506487) (lf 8707691956389057855526) (lf 155659)) (node (lf 57727112241161) (lf 1008922871206674499) (lf 57727112241161) (lf 57727112241161)) (node (lf 1441187619047702584) (lf 8265096220299510841420) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1153045214564942032) (lf 8781695088973470040072) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 900812293645844612) (lf 3457393) (lf 8707908139066776682552) (lf 900812293645844612)) (node (lf 130303739076749) (lf 7896125283639350624284) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259986953) (lf 1130538756333289492) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 882786895388737556) (lf 16577781927) (lf 16577781927))) (node (node (lf 3557007381) (lf 1144021518205829148) (lf 3557007381) (lf 3557007381)) (node (lf 93091568025198314593337364) (lf 7527091331768779194412) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12322920488879004368910) (lf 17181925552) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 7986913395) (lf 9076861016248450646038) (lf 7986913395) (lf 7986913395))) (node (node (lf 12751913102) (lf 963869282075697204) (lf 12751913102) (lf 12751913102)) (node (lf 12416639145) (lf 9371765743541136310324) (lf 12416639145) (lf 12416639145)) (node (lf 712789) (lf 675614713043927048) (lf 712789) (lf 712789)) (node (lf 1720444884563640382) (lf 1108016358136594464) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1597587) (lf 3293509) (lf 1153055656166457382) (lf 1597587)) (node (lf 128104447402121) (lf 7527028272577902870556) (lf 128104447402121) (lf 128104447402121)) (node (lf 1153027620096901296) (lf 1130484879457419272) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1990887) (lf 7305649320498383061004) (lf 1990887) (lf 1990887))) (node (node (lf 10537246853) (lf 3449251) (lf 8781587035567761784900) (lf 10537246853)) (node (lf 11142328850567594819598) (lf 8264916056523206393896) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128106595147913) (lf 138001057775648) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 936845489449074708) (lf 15906726091) (lf 15906726091))) (node (node (lf 954862087519248516) (lf 954855485616971816) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9002839869819446395028) (lf 8265060173910305767468) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728595) (lf 1130537660042870852) (lf 1728595) (lf 1728595)) (node (lf 16443547829) (lf 1071947978161569824) (lf 16443547829) (lf 16443547829))) (node (node (lf 1400995) (lf 900825483422752832) (lf 1400995) (lf 1400995)) (node (lf 1564861) (lf 7896161325630509187124) (lf 1564861) (lf 1564861)) (node (lf 1810643) (lf 1098953083653980168) (lf 1810643) (lf 1810643)) (node (lf 3187075) (lf 1062946280089419812) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 3293523) (lf 936857585956028486) (lf 10000375941)) (node (lf 8560118009301034107016) (lf 6715398554930970476572) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 125907840344261) (lf 140754333794312) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693605) (lf 6051207674188580175886) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171591) (lf 3539327) (lf 1153051260267364422) (lf 1171591)) (node (lf 97318524526761) (lf 7822284270745919422504) (lf 97318524526761) (lf 97318524526761)) (node (lf 1679437) (lf 1130511269615927332) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 8781587009179482718228) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 188425) (lf 918828892922937388) (lf 188425) (lf 188425)) (node (lf 101717107957911) (lf 7527091332868290822190) (lf 101717107957911) (lf 101717107957911)) (node (lf 117112149942421) (lf 140754334384208) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781975) (lf 1044936275599491104) (lf 16577781975) (lf 16577781975))) (node (node (lf 6641602578041397330052) (lf 1144021520621748288) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4094074925) (lf 7896125297933001785398) (lf 4094074925) (lf 4094074925)) (node (lf 761941) (lf 8781397851398063046664) (lf 761941) (lf 761941)) (node (lf 3244303) (lf 8707755005684329529380) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 140753864360052) (lf 10134560903)) (node (lf 59926403964965) (lf 7527091322972686172188) (lf 59926403964965) (lf 59926403964965)) (node (lf 127007083520135) (lf 1130517865209397262) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986815079) (lf 9076536752677232869390) (lf 7986815079) (lf 7986815079))) (node (node (lf 114358739894408) (lf 900827138327379996) (lf 9076870070726705397868) (lf 114358739894408)) (node (lf 12148170899) (lf 6641611587432091074604) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132676) (lf 1130533259983028262) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203773485231) (lf 1044931880640380950) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1286173) (lf 963865983540813870) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 7822338317239982850094) (lf 1515577) (lf 1515577)) (node (lf 65426781003847) (lf 140754334695542) (lf 65426781003847) (lf 65426781003847)) (node (lf 17248886969) (lf 1098987168514752544) (lf 17248886969) (lf 17248886969))) (node (node (lf 96218610196615) (lf 954875282128011340) (lf 96218610196615) (lf 96218610196615)) (node (lf 8523358271) (lf 7896161332227578953792) (lf 8523358271) (lf 8523358271)) (node (lf 8523604055) (lf 7305793433487435923464) (lf 8523604055) (lf 8523604055)) (node (lf 3326247) (lf 9076870031144286797860) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 1153029267886997542) (lf 1138821)) (node (lf 57728185999369) (lf 1144030866671910996) (lf 57728185999369) (lf 57728185999369)) (node (lf 1441187618913452064) (lf 9371954907919625748556) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 942183) (lf 1153051256106614792) (lf 942183) (lf 942183))) (node (node (lf 11476787339) (lf 3178869) (lf 1153051259327840312) (lf 11476787339)) (node (lf 8707709976289488486540) (lf 8265096193911231774748) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7047028805) (lf 1130504671606538262) (lf 7047028805) (lf 7047028805)) (node (lf 7047258153) (lf 1071938082556870676) (lf 7047258153) (lf 7047258153))) (node (node (lf 99516339626131) (lf 878297596123529256) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447589) (lf 7527136367765052981292) (lf 103916265447589) (lf 103916265447589)) (node (lf 663629) (lf 1130531062167699512) (lf 663629) (lf 663629)) (node (lf 16443662547) (lf 828752495148040224) (lf 16443662547) (lf 16443662547))) (node (node (lf 122058542596238) (lf 1144013272338382900) (lf 122058542596238) (lf 122058542596238)) (node (lf 12953526441) (lf 7896071253637961613364) (lf 12953526441) (lf 12953526441)) (node (lf 6510256201) (lf 8781325793804024987656) (lf 6510256201) (lf 6510256201)) (node (lf 141304358953199) (lf 792724804888477732) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2483101701) (lf 3227975) (lf 1044936280431722552) (lf 2483101701)) (node (lf 101716168319113) (lf 9371702679952213475356) (lf 101716168319113) (lf 101716168319113)) (node (lf 680003) (lf 1130493675550572552) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 792724803277864972) (lf 1925315) (lf 1925315))) (node (node (lf 13758603405) (lf 3391869) (lf 1153049061109858372) (lf 13758603405)) (node (lf 97318524477583) (lf 8264925063722461151272) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107132035209) (lf 138001997414432) (lf 128107132035209) (lf 128107132035209)) (node (lf 9224444023324234301610) (lf 1107982275289464852) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14429642899) (lf 1008898686447255592) (lf 14429642899) (lf 14429642899)) (node (lf 31339772796967) (lf 9371900847131911159852) (lf 31339772796967) (lf 31339772796967)) (node (lf 14295916691) (lf 1130531063107223622) (lf 14295916691) (lf 14295916691)) (node (lf 69826975260727) (lf 107763951239200) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 29139809902597) (lf 918841539252813888) (lf 29139809902597) (lf 29139809902597)) (node (lf 1564851) (lf 9371909858729212428340) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 792723703497785352) (lf 1827019) (lf 1827019)) (node (lf 3416479) (lf 7674674287159932289060) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221666949) (lf 3178841) (lf 140750777352262) (lf 13221666949)) (node (lf 7181017131) (lf 7895990175650529263644) (lf 7181017131) (lf 7181017131)) (node (lf 125908377247941) (lf 1130512367516958732) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 1071934784021987342) (lf 15906709733) (lf 15906709733))) (node (node (lf 11745222791) (lf 878296495806578716) (lf 1153049061915164752) (lf 11745222791)) (node (lf 11879702697) (lf 7896107275837910876200) (lf 11879702697) (lf 11879702697)) (node (lf 59928551661581) (lf 1130533259848810532) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 9003074038853966594068) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 270357) (lf 963864889196724268) (lf 270357) (lf 270357)) (node (lf 135802102669479) (lf 9371765740242601426990) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653364932) (lf 1130538761970434152) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204310323383) (lf 140749836845088) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8412526040113556504708) (lf 954873077803057219) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 499757) (lf 9371900852629469298742) (lf 499757) (lf 499757)) (node (lf 761885) (lf 891809492369981448) (lf 761885) (lf 761885)) (node (lf 3473693) (lf 8560226089090658467876) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208351879) (lf 3162467) (lf 8560172056890246201400) (lf 11208351879)) (node (lf 11068532865973856059404) (lf 7379562406379015110684) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8486466154191170060422) (lf 140754333843470) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927719) (lf 140749300678670) (lf 7449927719) (lf 7449927719))) (node (node (lf 114361021595784) (lf 954852741669879836) (lf 114361021595784) (lf 114361021595784)) (node (lf 16308920467) (lf 7822203208151649861676) (lf 16308920467) (lf 16308920467)) (node (lf 8707854107422429315212) (lf 140754334040102) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407344877742) (lf 7674674279463350894614) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 85837127663781805736280084) (lf 1144009973803499566) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35737953558569) (lf 7896161322331974303790) (lf 35737953558569) (lf 35737953558569)) (node (lf 118211661586583) (lf 6051198663690790535176) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753999036600) (lf 1062963868517138464) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 127005875364007) (lf 963882476215304259) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575607) (lf 9371909865326282195008) (lf 12953575607) (lf 12953575607)) (node (lf 1843423) (lf 8781532959386884407304) (lf 1843423) (lf 1843423)) (node (lf 3391789) (lf 882802295128490022) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138823) (lf 3440961) (lf 1153035864956862502) (lf 1138823)) (node (lf 101716168335525) (lf 1144031961552699459) (lf 101716168335525) (lf 101716168335525)) (node (lf 141300197728441) (lf 9371954913417183887446) (lf 141300197728441) (lf 141300197728441)) (node (lf 548899) (lf 792714907673067532) (lf 548899) (lf 548899))) (node (node (lf 42334217805837) (lf 3309941) (lf 8560181070686570725444) (lf 42334217805837)) (node (lf 25841409253391) (lf 9371954881531346681884) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436416009) (lf 1130533258909286422) (lf 5436416009) (lf 5436416009)) (node (lf 15638257833) (lf 792723704303091732) (lf 15638257833) (lf 15638257833))) (node (node (lf 117108525670533) (lf 900812295390167080) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702591025317) (lf 9371810775139363586092) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436448841) (lf 1130537659237564472) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 1071946878649925664) (lf 2007157) (lf 2007157))) (node (node (lf 6510092321) (lf 900827140072210486) (lf 6510092321) (lf 6510092321)) (node (lf 499755) (lf 7822320306140008218676) (lf 499755) (lf 499755)) (node (lf 1549291054145634376) (lf 96766150311944) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 9445881521099197104318) (lf 8560036937906308562980) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4630618117) (lf 3457357) (lf 1107986675215024184) (lf 4630618117)) (node (lf 128105521225897) (lf 7084324429206577840156) (lf 128105521225897) (lf 128105521225897)) (node (lf 1728707) (lf 1130511267736879112) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 140749300662284) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112711552966797) (lf 3506557) (lf 1153052359644790852) (lf 112711552966797)) (node (lf 131403384971407) (lf 7822230227550390878248) (lf 131403384971407) (lf 131403384971407)) (node (lf 1044945627757707400) (lf 135247849324571) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315742765) (lf 7305793440084505690132) (lf 7315742765) (lf 7315742765))) (node (node (lf 963870385950048390) (lf 783720904101576748) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 65425170161703) (lf 6715425586424339398702) (lf 65425170161703) (lf 65425170161703)) (node (lf 1744981) (lf 1130538759688732742) (lf 1744981) (lf 1744981)) (node (lf 13798700558169410289718) (lf 129754184122400) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 88255274414891845003001860) (lf 963875884313002048) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 2056371) (lf 7896071254737473241142) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 8707601867903835865096) (lf 2056395) (lf 2056395)) (node (lf 3383707) (lf 1153022670682914852) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2617319431) (lf 3391835) (lf 140751448440912) (lf 2617319431)) (node (lf 11611234443) (lf 7084360458003596869660) (lf 11611234443) (lf 11611234443)) (node (lf 8412634141899923931268) (lf 1130534357749841932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 792723703900438542) (lf 16443613413) (lf 16443613413))) (node (node (lf 11879440521) (lf 810737553593761820) (lf 1153051260938453072) (lf 11879440521)) (node (lf 12953460909) (lf 8265060171711282511912) (lf 12953460909) (lf 12953460909)) (node (lf 114912724082885) (lf 140754334023716) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 828744798566613014) (lf 1957999) (lf 1957999))) (node (node (lf 3825475593) (lf 1008900880973979692) (lf 3825475593) (lf 3825475593)) (node (lf 105015642742935) (lf 7896071250339426730030) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002017000365523092) (lf 140753326931995) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896681) (lf 1062957271447273504) (lf 16577896681) (lf 16577896681))) (node (node (lf 56628540153895) (lf 963880277192015939) (lf 56628540153895) (lf 56628540153895)) (node (lf 12953559197) (lf 7822320312737077985344) (lf 12953559197) (lf 12953559197)) (node (lf 14832804045) (lf 140749300629512) (lf 14832804045) (lf 14832804045)) (node (lf 3227941) (lf 9076734923155465437220) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13356032135) (lf 3178857) (lf 8560181064089500958776) (lf 13356032135)) (node (lf 130304007577771) (lf 8265006121918684200988) (lf 130304007577771) (lf 130304007577771)) (node (lf 4899528773) (lf 1130504671472320532) (lf 4899528773) (lf 4899528773)) (node (lf 16040927463) (lf 8781713106670514438158) (lf 16040927463) (lf 16040927463))) (node (node (lf 10134659219) (lf 963856087936163868) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412517) (lf 7084360466799689891884) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436399631) (lf 138001998282822) (lf 5436399631) (lf 5436399631)) (node (lf 7449976937) (lf 7305793441184017317910) (lf 7449976937) (lf 7449976937))) (node (node (lf 121506572181645) (lf 864790095440904244) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362543157) (lf 9371909855430677545006) (lf 4362543157) (lf 4362543157)) (node (lf 1108007568553951430) (lf 7231790284410349322248) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056427) (lf 1071984262045827104) (lf 2056427) (lf 2056427))) (node (node (lf 8486322021408760414342) (lf 1008918479804039244) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819292335) (lf 9371864833728054919240) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 8707754990291166740488) (lf 1843297) (lf 1843297)) (node (lf 3408175) (lf 1062946280223637542) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 7231952430489609371686) (lf 155653)) (node (lf 57727112241189) (lf 963886874261880899) (lf 57727112241189) (lf 57727112241189)) (node (lf 2089151) (lf 9371909869724328706120) (lf 2089151) (lf 2089151)) (node (lf 1153045214564942032) (lf 8781587002582412951560) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11342520453) (lf 3285391) (lf 8707800052675719594040) (lf 11342520453)) (node (lf 103915728511117) (lf 8265042150715703230492) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120453641) (lf 1130533258775068692) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 738671705165398036) (lf 16040911047) (lf 16040911047))) (node (node (lf 945853788350218387) (lf 1008913529384468508) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 64324987297813) (lf 8264952087519248678956) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322848423588385046542) (lf 134152230699035) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 202317522370640) (lf 8707908120375079010326) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 120958896808076) (lf 918833290969448500) (lf 120958896808076) (lf 120958896808076)) (node (lf 12416639157) (lf 7822239241346715402292) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 8781316786604770230280) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711431637323710524) (lf 1108015258624950304) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 1335435) (lf 3178821) (lf 9076861025044543668262) (lf 1335435)) (node (lf 128104984289447) (lf 6346436651858344083484) (lf 128104984289447) (lf 128104984289447)) (node (lf 1153027620231151800) (lf 138005219033115) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876163) (lf 1062926485121400844) (lf 1876163) (lf 1876163))) (node (node (lf 13758472331) (lf 3277175) (lf 1153030369411907652) (lf 13758472331)) (node (lf 11142328850567594852390) (lf 7527046293573482151976) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 110514274869385) (lf 11811422235) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 6789149498030877360148) (lf 1925227) (lf 1925227))) (node (node (lf 954862087519248530) (lf 918841537642201128) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 6936804533563976614036) (lf 9371846803936382615596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101206733) (lf 1130531062973005892) (lf 15101206733) (lf 15101206733)) (node (lf 16443662549) (lf 882796790993436704) (lf 16443662549) (lf 16443662549))) (node (node (lf 417827) (lf 1008913531129298998) (lf 417827) (lf 417827)) (node (lf 417835) (lf 7896125296833490157620) (lf 417835) (lf 417835)) (node (lf 778267) (lf 1044909887320227848) (lf 778267) (lf 778267)) (node (lf 17248821441) (lf 891809494249029668) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10000343173) (lf 3457359) (lf 1062957276011003972) (lf 10000343173)) (node (lf 8560081976655523119240) (lf 8264916049926136627228) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 97926681115941660810297348) (lf 1130534357481406472) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 9076861010750892507148) (lf 7047258149) (lf 7047258149))) (node (node (lf 1215997189164187654) (lf 3441023) (lf 1153049061244076102) (lf 1215997189164187654)) (node (lf 8781505959783715651726) (lf 7896026211044618059816) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15772262603) (lf 96768029392923) (lf 15772262603) (lf 15772262603)) (node (lf 7315693645) (lf 8707754996888236507156) (lf 7315693645) (lf 7315693645))) (node (node (lf 3825475607) (lf 878307491996762156) (lf 3825475607) (lf 3825475607)) (node (lf 93696104730989123407757334) (lf 8264952088618760306734) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135043605) (lf 1130534362313244752) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783975) (lf 882806686598234144) (lf 17114783975) (lf 17114783975))) (node (node (lf 99517145063557) (lf 1008913531800387648) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362575917) (lf 7896107283534492270646) (lf 4362575917) (lf 4362575917)) (node (lf 794717) (lf 7674593206973476683784) (lf 794717) (lf 794717)) (node (lf 3178765) (lf 1153029267752779812) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764917767) (lf 3318163) (lf 1108015262517346412) (lf 4764917767)) (node (lf 8633859947400709554314) (lf 9371756723147742019612) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217821732469624815622) (lf 1130504671069667342) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 8560027918612425900046) (lf 15369543845) (lf 15369543845))) (node (node (lf 14027202701) (lf 864776894858919964) (lf 1153051262549065832) (lf 14027202701)) (node (lf 3691405331) (lf 8265105207707556298792) (lf 3691405331) (lf 3691405331)) (node (lf 114912724033677) (lf 1130512369261789222) (lf 114912724033677) (lf 114912724033677)) (node (lf 909359) (lf 7674584207470803320854) (lf 909359) (lf 909359))) (node (node (lf 237595) (lf 864786790463569966) (lf 237595) (lf 237595)) (node (lf 9076626847213796245654) (lf 7896107279136445759534) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7986667591) (lf 140754334629998) (lf 7986667591) (lf 7986667591)) (node (lf 17248985321) (lf 936857579513495584) (lf 17248985321) (lf 17248985321))) (node (node (lf 88859811120682653817520134) (lf 1144024267454660680) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564735) (lf 7896125303430559924288) (lf 1564735) (lf 1564735)) (node (lf 794719) (lf 8707691939896383438856) (lf 794719) (lf 794719)) (node (lf 3227943) (lf 8781713118765142343716) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548875) (lf 3359035) (lf 8781478932684030279718) (lf 548875)) (node (lf 31338833158153) (lf 1008922877850550356) (lf 31338833158153) (lf 31338833158153)) (node (lf 11806208975238779568160) (lf 9371900864724097204300) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 140752589668560) (lf 1153049057083326472) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 1006739467) (lf 3482023) (lf 8781695115361749106744) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 8265060165114212745244) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436416069) (lf 140754333892628) (lf 5436416069) (lf 5436416069)) (node (lf 15503777959) (lf 936830091722489876) (lf 15503777959) (lf 15503777959))) (node (node (lf 5704491029) (lf 774711505823563816) (lf 5704491029) (lf 5704491029)) (node (lf 101716973740197) (lf 7896026213243641315372) (lf 101716973740197) (lf 101716973740197)) (node (lf 1712209) (lf 1130511270958104632) (lf 1712209) (lf 1712209)) (node (lf 7852679251) (lf 1153051257046138902) (lf 7852679251) (lf 7852679251))) (node (node (lf 14899396750) (lf 1008905283517022260) (lf 14899396750) (lf 14899396750)) (node (lf 106115288703145) (lf 7379562419573154644020) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510272585) (lf 6789077433839769534472) (lf 6510272585) (lf 6510272585)) (node (lf 1720444884563509310) (lf 140753461166112) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 882806693846089784) (lf 7158066364012550996100)) (node (lf 101716705222821) (lf 7822176177757792567324) (lf 101716705222821) (lf 101716705222821)) (node (lf 565315) (lf 1130485978969063432) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 7674584201973245181964) (lf 1892547) (lf 1892547))) (node (node (lf 11610988677) (lf 3187075) (lf 1153035866970128452) (lf 11610988677)) (node (lf 97318524510375) (lf 9371720700947792756776) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107132035269) (lf 107756703186971) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726059) (lf 1044931880506163220) (lf 15906726059) (lf 15906726059))) (node (node (lf 1237015) (lf 954870334661230632) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 9371864818334892130348) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167571) (lf 1130538759554515012) (lf 5839167571) (lf 5839167571)) (node (lf 16443416757) (lf 1107976775717404704) (lf 16443416757) (lf 16443416757))) (node (node (lf 1466531) (lf 900827140743299136) (lf 1466531) (lf 1466531)) (node (lf 1548467) (lf 8265096207105371308084) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 1107960283042938888) (lf 1810635) (lf 1810635)) (node (lf 3293443) (lf 1071953479344177188) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074117765) (lf 3424597) (lf 1044943977013116998) (lf 11074117765)) (node (lf 1400875) (lf 7084333436405832597532) (lf 1400875) (lf 1400875)) (node (lf 112713432342661) (lf 1130484879725854732) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564549) (lf 738668406630514702) (lf 7852564549) (lf 7852564549))) (node (node (lf 11745222791) (lf 123156241842243) (lf 1153052359779008582) (lf 11745222791)) (node (lf 106114751783085) (lf 8265006128515753967656) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928820162629) (lf 891802890870751259) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307497500845) (lf 8707908119275567382548) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 466967) (lf 918841537910636588) (lf 466967) (lf 466967)) (node (lf 105015777091751) (lf 7822239238048180518958) (lf 105015777091751) (lf 105015777091751)) (node (lf 134705007206597) (lf 1130533264412213352) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781943) (lf 1062950674377408544) (lf 16577781943) (lf 16577781943))) (node (node (lf 8412526040113757855906) (lf 918844280247222339) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4094074909) (lf 8265060179407863906358) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 1153012773199069192) (lf 6241820701) (lf 6241820701)) (node (lf 3408153) (lf 8781541981979301953572) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 140753998577782) (lf 11208302727)) (node (lf 59926403915789) (lf 7896026204447548293148) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035945575462789314) (lf 1130531059349127182) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274567) (lf 1153011674090078222) (lf 7047274567) (lf 7047274567))) (node (node (lf 936845489046913160) (lf 918823944650850332) (lf 1153052362329145452) (lf 936845489046913160)) (node (lf 16308936883) (lf 6715398563727063498796) (lf 16308936883) (lf 16308936883)) (node (lf 8117504253868195217548) (lf 1130534359494672422) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773452463) (lf 1071953478404653078) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18143888187405) (lf 1008901984982138926) (lf 18143888187405) (lf 18143888187405)) (node (lf 35737953558581) (lf 7896125293534955274286) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426780905495) (lf 8781280757807751200776) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753999134952) (lf 1107994367903711264) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 127005338443943) (lf 954875276826345539) (lf 127005338443943) (lf 127005338443943)) (node (lf 4228309039) (lf 8265096213702441074752) (lf 4228309039) (lf 4228309039)) (node (lf 1040479) (lf 7674728314962298044424) (lf 1040479) (lf 1040479)) (node (lf 3424553) (lf 1153052357497307172) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1153030367398641702) (lf 1204357)) (node (lf 10920940896786378440740) (lf 1008923970718318659) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 141300197744825) (lf 8265105231896812109908) (lf 141300197744825) (lf 141300197744825)) (node (lf 843843) (lf 1153052355618258952) (lf 843843) (lf 843843))) (node (node (lf 13624270987) (lf 3195253) (lf 1153052358839484472) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 9371900838335818137628) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 4899512329) (lf 1130511268676403222) (lf 4899512329) (lf 4899512329)) (node (lf 7047028777) (lf 1098959680723746836) (lf 7047028777) (lf 7047028777))) (node (node (lf 117108525670547) (lf 810740302842593320) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916265447573) (lf 7822284272944942678060) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510223433) (lf 1062950674377408539) (lf 6510223433) (lf 6510223433)) (node (lf 16577880275) (lf 891802890870751264) (lf 16577880275) (lf 16577880275))) (node (node (lf 4362346525) (lf 864791194952532022) (lf 4362346525) (lf 4362346525)) (node (lf 864792845495992488) (lf 8265006135112823734324) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 794709) (lf 1153003977105915912) (lf 794709) (lf 794709)) (node (lf 141304358887615) (lf 6789149506826970382372) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 1062950678941237304) (lf 4630585349)) (node (lf 128105521160357) (lf 6420241642551826022428) (lf 128105521160357) (lf 128105521160357)) (node (lf 1614019) (lf 1130494775062216712) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 828759097855115276) (lf 1925283) (lf 1925283))) (node (node (lf 13758734477) (lf 3416479) (lf 8781713136357328388164) (lf 13758734477)) (node (lf 131403519221927) (lf 9371729708147047514152) (lf 131403519221927) (lf 131403519221927)) (node (lf 1044949476249747652) (lf 138004279394336) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1941613) (lf 140749300727828) (lf 1941613) (lf 1941613))) (node (node (lf 12282159239) (lf 1008913530189774888) (lf 12282159239) (lf 12282159239)) (node (lf 31339772698647) (lf 8265105209906579554348) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134419) (lf 1130533262130511942) (lf 14430134419) (lf 14430134419)) (node (lf 69826975031351) (lf 108863462883360) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 29140078338053) (lf 954868685058244672) (lf 29140078338053) (lf 29140078338053)) (node (lf 1564843) (lf 9371954894725486215220) (lf 1564843) (lf 1564843)) (node (lf 2056415) (lf 6789140484234552836104) (lf 2056415) (lf 2056415)) (node (lf 3482023) (lf 8560118002699601379364) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221798021) (lf 3211609) (lf 1044949474571255888) (lf 13221798021)) (node (lf 3154468875) (lf 8264925057125391384604) (lf 3154468875) (lf 3154468875)) (node (lf 117111747289221) (lf 1130517865075179532) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 1107963581577822222) (lf 16443580645) (lf 16443580645))) (node (node (lf 9597722761) (lf 783715955829489692) (lf 8781713142954398154832) (lf 9597722761)) (node (lf 12953460911) (lf 8265042157312772997160) (lf 12953460911) (lf 12953460911)) (node (lf 100344827939109294114947140) (lf 1130534359360454692) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307833036972) (lf 9076861015148939018260) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 3825377289) (lf 963864884029186092) (lf 3825377289) (lf 3825377289)) (node (lf 135802102669463) (lf 7379562416274619760686) (lf 135802102669463) (lf 135802102669463)) (node (lf 990909030104334484) (lf 140754334580840) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204310192311) (lf 891820483057057824) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1368103) (lf 954873085252239432) (lf 1368103) (lf 1368103)) (node (lf 499741) (lf 9371909859828724056118) (lf 499741) (lf 499741)) (node (lf 15101305045) (lf 1044931879700856840) (lf 15101305045) (lf 15101305045)) (node (lf 3490077) (lf 8707800041680603316260) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355835527) (lf 3195235) (lf 8707746009480191049784) (lf 13355835527)) (node (lf 11068532865973856010252) (lf 7527136358968959959068) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1035945575395639430) (lf 1130493676355878932) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798663) (lf 1153022669206519822) (lf 7986798663) (lf 7986798663))) (node (node (lf 1543675923) (lf 954848888547205148) (lf 1543675923) (lf 1543675923)) (node (lf 8929043885775664726162) (lf 7895990184446622285868) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898083468) (lf 138001058758712) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139654017663150) (lf 8707691947592964833302) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 85837127663781805736280076) (lf 1144009971319988270) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4362543159) (lf 8265096203806836424750) (lf 4362543159) (lf 4362543159)) (node (lf 135804653068487) (lf 6124985639985762959368) (lf 135804653068487) (lf 135804653068487)) (node (lf 140753864818872) (lf 1071971067906097184) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 6715398561535624495238) (lf 963882483530252364) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953575599) (lf 9371954901322555981888) (lf 12953575599) (lf 12953575599)) (node (lf 17114587351) (lf 1153029265873731592) (lf 17114587351) (lf 17114587351)) (node (lf 3457325) (lf 891809494383247398) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204359) (lf 3473729) (lf 8707908129171172032550) (lf 1204359)) (node (lf 92919941079177) (lf 1144031966183538774) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197728433) (lf 137998775836694) (lf 141300197728433) (lf 141300197728433)) (node (lf 106994141370981130044981282) (lf 96766418747404) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9887797112474035109892) (lf 3342709) (lf 8707755023276515573828) (lf 9887797112474035109892)) (node (lf 61026049810471) (lf 6420241649148895789096) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729796874249) (lf 1130537656955863062) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 7305649324896429572116) (lf 15638241481) (lf 15638241481))) (node (node (lf 117110136348821) (lf 900812289283219496) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702591025301) (lf 7527172396562072010796) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223437) (lf 1130538758749208632) (lf 6510223437) (lf 6510223437)) (node (lf 7852679221) (lf 1107975676205760544) (lf 7852679221) (lf 7852679221))) (node (node (lf 1335331) (lf 954863187500105782) (lf 1335331) (lf 1335331)) (node (lf 499739) (lf 7896107282434980642868) (lf 499739) (lf 499739)) (node (lf 778333) (lf 828737101985218568) (lf 778333) (lf 778333)) (node (lf 9408965512754617893054) (lf 8707610890496253411364) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2483200005) (lf 3490125) (lf 140749837828152) (lf 2483200005)) (node (lf 128104984289417) (lf 7379472334386467536924) (lf 128104984289417) (lf 128104984289417)) (node (lf 1613893) (lf 1130512367248523272) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 8707691942095406694412) (lf 1876069) (lf 1876069))) (node (node (lf 7527046286980775231620) (lf 3539325) (lf 8560226107782356140102) (lf 7527046286980775231620)) (node (lf 131403384938639) (lf 7896017203845363302440) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044949476249747592) (lf 138005219033120) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 893029) (lf 7674728321559367811092) (lf 893029) (lf 893029))) (node (node (lf 1543675913) (lf 810742501865848876) (lf 1543675913) (lf 1543675913)) (node (lf 65424633159703) (lf 7084360467899201519662) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241820741) (lf 140754334302278) (lf 6241820741) (lf 6241820741)) (node (lf 13798732086115580952630) (lf 130853695766560) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 88255274414894044026257412) (lf 963875879145463872) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 2056363) (lf 8265006136212335362102) (lf 2056363) (lf 2056363)) (node (lf 1126021967398977738) (lf 8781388844198808289288) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3178761) (lf 7305793448880598712356) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764803079) (lf 3440987) (lf 1062977067220303976) (lf 4764803079)) (node (lf 15772000427) (lf 7379508363183486566428) (lf 15772000427) (lf 15772000427)) (node (lf 8412670170696942895236) (lf 1130537656284774412) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 6789140487533087719438) (lf 15906676933) (lf 15906676933))) (node (node (lf 14026924169) (lf 810733699330375708) (lf 1153052360450097232) (lf 14026924169)) (node (lf 12953460905) (lf 9371864816135868874792) (lf 12953460905) (lf 12953460905)) (node (lf 114912724082829) (lf 96768163627035) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449960495) (lf 891795194289324054) (lf 7449960495) (lf 7449960495))) (node (node (lf 270345) (lf 1008913530458210348) (lf 270345) (lf 270345)) (node (lf 135801968320663) (lf 8265006131814288850990) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653250196) (lf 140754334613612) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577896633) (lf 1071964470836232224) (lf 16577896633) (lf 16577896633))) (node (node (lf 30239724199943) (lf 963880284506996808) (lf 30239724199943) (lf 30239724199943)) (node (lf 12685058221) (lf 7896107289032050409536) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 7231952413996934955016) (lf 14832803997) (lf 14832803997)) (node (lf 3260709) (lf 1153035864822644772) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1122313) (lf 3211625) (lf 8707755016679445807160) (lf 1122313)) (node (lf 130303739125925) (lf 9371810766343270563868) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259987013) (lf 1130511268542185492) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 9076861011850404134926) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013707411) (lf 963877533110681628) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 7379508371979579588652) (lf 31339638464533) (lf 31339638464533)) (node (lf 6376005647) (lf 138002669371472) (lf 6376005647) (lf 6376005647)) (node (lf 7449976913) (lf 8781532967083465801750) (lf 7449976913) (lf 7449976913))) (node (node (lf 121508719730837) (lf 900818886352863267) (lf 121508719730837) (lf 121508719730837)) (node (lf 3825639465) (lf 9371954891426951331886) (lf 3825639465) (lf 3825639465)) (node (lf 999917328870719638) (lf 7305577260705321746440) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 208914994790492) (lf 1108013059601661984) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 8486322024707295297670) (lf 1144026466477916236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1564855) (lf 7896161336625625464904) (lf 1564855) (lf 1564855)) (node (lf 6510223393) (lf 9002902895471056437256) (lf 6510223393) (lf 6510223393)) (node (lf 3457327) (lf 1071953479478394918) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 548869) (lf 3408183) (lf 7674674288259443916838) (lf 548869)) (node (lf 31338833174537) (lf 963886881576763476) (lf 31338833174537) (lf 31338833174537)) (node (lf 1581121) (lf 9371954905720602493000) (lf 1581121) (lf 1581121)) (node (lf 123709958095056) (lf 1153035862943596552) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 13490004101) (lf 3375473) (lf 8781587028970692018232) (lf 13490004101)) (node (lf 130304812916909) (lf 9371846795140289593372) (lf 130304812916909) (lf 130304812916909)) (node (lf 7047028807) (lf 1130534358286712852) (lf 7047028807) (lf 7047028807)) (node (lf 16040911015) (lf 96766955618324) (lf 16040911015) (lf 16040911015))) (node (node (lf 1220629) (lf 1144003926019784732) (lf 1220629) (lf 1220629)) (node (lf 93089501971846011145191444) (lf 9371756731943835041836) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12322920488879407054862) (lf 138005085290612) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 202317522337872) (lf 8781695096670051434518) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 990895282651824268) (lf 954862087988478004) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 106115288719529) (lf 7896026217641687826484) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510272597) (lf 9002677715489687502856) (lf 6510272597) (lf 6510272597)) (node (lf 2089087) (lf 140753326932000) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597579) (lf 3195205) (lf 1153051258119880742) (lf 1597579)) (node (lf 101716168335497) (lf 6641584557038233780252) (lf 101716168335497) (lf 101716168335497)) (node (lf 1153027620231151792) (lf 1130480481410842632) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876131) (lf 1071933684510359564) (lf 1876131) (lf 1876131))) (node (node (lf 95118293049483) (lf 3309943) (lf 8560226106682844512324) (lf 95118293049483)) (node (lf 11142328842320922066958) (lf 7822194198753371848744) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128107132035271) (lf 16845766688) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976939) (lf 828759098391986196) (lf 7449976939) (lf 7449976939))) (node (node (lf 954862087049461892) (lf 954855485616750627) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002857885867424759972) (lf 7822338316140471222316) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101206729) (lf 1130533261996294212) (lf 15101206729) (lf 15101206729)) (node (lf 16443662517) (lf 936839987327189024) (lf 16443662517) (lf 16443662517))) (node (node (lf 1351843) (lf 1144014371850010678) (lf 1351843) (lf 1351843)) (node (lf 417819) (lf 8265060178308352278580) (lf 417819) (lf 417819)) (node (lf 12765570287955020955674) (lf 1062924286098145288) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 141304291655872) (lf 936845490522816548) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 11074084997) (lf 3490127) (lf 1071964475265761348) (lf 11074084997)) (node (lf 8560118005452542083208) (lf 9371720694350722990108) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 97926681115943859833552900) (lf 1130537656016338952) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 1153052355886694412) (lf 7852630117) (lf 7852630117))) (node (node (lf 1171595) (lf 3473791) (lf 8781713137456840015942) (lf 1171595)) (node (lf 8781505959783715618958) (lf 8264961092519480180776) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13758980235) (lf 138000521789476) (lf 13758980235) (lf 13758980235)) (node (lf 7315693613) (lf 8781541973183208931348) (lf 7315693613) (lf 7315693613))) (node (node (lf 270359) (lf 900814494413422636) (lf 270359) (lf 270359)) (node (lf 93696104730988573316399126) (lf 9371756733043346669614) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974726246480931749908) (lf 1130537660848177232) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783959) (lf 891813885987192864) (lf 17114783959) (lf 17114783959))) (node (node (lf 99517413499013) (lf 1144019869408149568) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362575901) (lf 8265042165009354391606) (lf 4362575901) (lf 4362575901)) (node (lf 6510321693) (lf 8560036922513145774088) (lf 6510321693) (lf 6510321693)) (node (lf 3244301) (lf 7674737337554715590692) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 140753327489132) (lf 4765048839)) (node (lf 1417261) (lf 7084369465202851627036) (lf 1417261) (lf 1417261)) (node (lf 127008023060679) (lf 1130511268139532302) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 8707601871202370748430) (lf 1892455) (lf 1892455))) (node (node (lf 14027202697) (lf 878307490923020316) (lf 1153052362060709992) (lf 14027202697)) (node (lf 7717969971) (lf 9371909852132142661672) (lf 7717969971) (lf 7717969971)) (node (lf 130306960629957) (lf 1130517866820010022) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438324271) (lf 8781388851895389683734) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 221203) (lf 900827139535339566) (lf 221203) (lf 221203)) (node (lf 9076653869361651826838) (lf 8265042160611307880494) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5839052823) (lf 1130538762775740532) (lf 5839052823) (lf 5839052823)) (node (lf 17248985273) (lf 1044943972181000224) (lf 17248985273) (lf 17248985273))) (node (node (lf 88859811120685952352403462) (lf 1144024264971190339) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592311) (lf 8265060184905422045248) (lf 4362592311) (lf 4362592311)) (node (lf 8523620447) (lf 8781478916191355863048) (lf 8523620447) (lf 8523620447)) (node (lf 3260711) (lf 9076861023945032040484) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 1153022670817132582) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 1144030864524427348) (lf 57728185999397) (lf 57728185999397)) (node (lf 1441187619047702560) (lf 8265105227498765598796) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 140752589652176) (lf 8781713103371979554824) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 9597722763) (lf 3506545) (lf 8781713129760258621496) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 9371864809538799108124) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729796874309) (lf 1130493676490096662) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 1044916484389994516) (lf 1908841) (lf 1908841))) (node (node (lf 5704687637) (lf 878296496611885096) (lf 5704687637) (lf 5704687637)) (node (lf 101716973740181) (lf 8264961094718503436332) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436448841) (lf 1130512370469748792) (lf 5436448841) (lf 5436448841)) (node (lf 7852679219) (lf 747687700647411744) (lf 7852679219) (lf 7852679219))) (node (node (lf 14899724438) (lf 1008905279020490804) (lf 14899724438) (lf 14899724438)) (node (lf 12953526453) (lf 7527136372163099492404) (lf 12953526453) (lf 12953526453)) (node (lf 794711) (lf 7305586267904576503816) (lf 794711) (lf 794711)) (node (lf 1720444884026638398) (lf 1108019656671526944) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 1089541) (lf 3162439) (lf 891813893100847160) (lf 1089541)) (node (lf 97318121808009) (lf 7895963154052764991516) (lf 97318121808009) (lf 97318121808009)) (node (lf 581699) (lf 74768938393608) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 8781388846397831544844) (lf 1892515) (lf 1892515))) (node (node (lf 13758472325) (lf 3219847) (lf 8707908145663846449220) (lf 13758472325)) (node (lf 131403519221931) (lf 6715398561528040243240) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912455598217) (lf 138001863180320) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943819) (lf 1062946279015677972) (lf 16040943819) (lf 16040943819))) (node (node (lf 5838921751) (lf 963862690173468712) (lf 5838921751) (lf 5838921751)) (node (lf 9002857885867424645268) (lf 7896161321232462676012) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102158438002440724053245970) (lf 140754334285892) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1103514964915290292) (lf 140748628738080) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1351717) (lf 918839888039215168) (lf 1351717) (lf 1351717)) (node (lf 1548459) (lf 9371900851529957670964) (lf 1548459) (lf 1548459)) (node (lf 2056413) (lf 140746615422984) (lf 2056413) (lf 2056413)) (node (lf 3318163) (lf 140749300858916) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 1062958375522631750) (lf 13221601413)) (node (lf 3154485291) (lf 7527055294175667142684) (lf 3154485291) (lf 3154485291)) (node (lf 117111478853765) (lf 138000521592844) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 96766552965134) (lf 7852564517) (lf 7852564517))) (node (node (lf 1433743) (lf 756694358065217564) (lf 1153055658313941062) (lf 1433743)) (node (lf 11879702701) (lf 7527172394363048755240) (lf 11879702701) (lf 11879702701)) (node (lf 44535388872717) (lf 1130512369127571492) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307833233612) (lf 8781695095570539806740) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 2214764553) (lf 954857689941966892) (lf 2214764553) (lf 2214764553)) (node (lf 105015777091735) (lf 7896026214343152943150) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510330671253) (lf 1130534363923857512) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577650871) (lf 1071957873766367264) (lf 16577650871) (lf 16577650871))) (node (node (lf 8412490009117514285188) (lf 918844288233209928) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 499765) (lf 9371864823832450269238) (lf 499765) (lf 499765)) (node (lf 761933) (lf 828759097586679816) (lf 761933) (lf 761933)) (node (lf 3375389) (lf 9002902910864219226148) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 7305793459875714990136) (lf 13355786375)) (node (lf 11068532865973856059428) (lf 8264961085922410414108) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 963880284776317062) (lf 1130533258372415502) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274535) (lf 882802293517877262) (lf 7047274535) (lf 7047274535))) (node (node (lf 114361021612172) (lf 918820090991370268) (lf 1153055660864077932) (lf 114361021612172)) (node (lf 12282388627) (lf 7084333445201925619756) (lf 12282388627) (lf 12282388627)) (node (lf 8707800064226900869260) (lf 1130537658029604902) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139654017663206) (lf 140749300744214) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 33537050976269) (lf 1008901980485607470) (lf 33537050976269) (lf 33537050976269)) (node (lf 31339772813353) (lf 8265060175009817395246) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038389123694614) (lf 5534689829625983565832) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140753999134904) (lf 140750776483872) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 127005875314855) (lf 954875284275494988) (lf 127005875314855) (lf 127005875314855)) (node (lf 8523341879) (lf 9371900858127027437632) (lf 8523341879) (lf 8523341879)) (node (lf 15101321431) (lf 8560172030501967134728) (lf 15101321431) (lf 15101321431)) (node (lf 3457321) (lf 1153055656032239652) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 8707800042780114944038) (lf 1335429)) (node (lf 10920940896786378440712) (lf 1008923977362178134) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 141300197744817) (lf 9371909876321398472788) (lf 141300197744817) (lf 141300197744817)) (node (lf 876611) (lf 1153055654153191432) (lf 876611) (lf 876611))) (node (node (lf 909820592747806859) (lf 3228021) (lf 1153055657374416952) (lf 909820592747806859)) (node (lf 8707709976289488437388) (lf 8265105201110486532124) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729259970569) (lf 1130517865746268182) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282128667113555558440) (lf 1107966880112705556) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117110136283283) (lf 819747502097350696) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702859493557) (lf 7896071249239915102252) (lf 134702859493557) (lf 134702859493557)) (node (lf 663625) (lf 1130533261190987832) (lf 663625) (lf 663625)) (node (lf 16577880243) (lf 936838887815544864) (lf 16577880243) (lf 16577880243))) (node (node (lf 6509830173) (lf 878307492667850806) (lf 6509830173) (lf 6509830173)) (node (lf 516157) (lf 9371810779537410097204) (lf 516157) (lf 516157)) (node (lf 696393) (lf 738665108095631368) (lf 696393) (lf 696393)) (node (lf 9445881521099734106334) (lf 7305658340891777351716) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1409392645) (lf 3342663) (lf 1071957878195994680) (lf 1409392645)) (node (lf 128104447385737) (lf 6641602571436743295004) (lf 128104447385737) (lf 128104447385737)) (node (lf 1630403) (lf 138000521560072) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 891809492638416908) (lf 1990851) (lf 1990851))) (node (node (lf 95118293049477) (lf 3441021) (lf 9076861041537218084932) (lf 95118293049477)) (node (lf 131404458762415) (lf 6715425583125804515368) (lf 131404458762415) (lf 131404458762415)) (node (lf 936859236700815496) (lf 138004547862560) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 893035) (lf 8707691946493453205524) (lf 893035) (lf 893035))) (node (node (lf 14429642887) (lf 1144006675268616232) (lf 14429642887) (lf 14429642887)) (node (lf 65424767508519) (lf 9371909854331165917228) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309182611) (lf 1130534361642156102) (lf 16309182611) (lf 16309182611)) (node (lf 13798732086116386390102) (lf 114361021104160) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 88255274414894044227608610) (lf 954868679756505152) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 2056383) (lf 7379562420672666271798) (lf 2056383) (lf 2056383)) (node (lf 1728715) (lf 7674584199774221926408) (lf 1728715) (lf 1728715)) (node (lf 3514795) (lf 8707691955289546227748) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7231862348606289805445) (lf 3277145) (lf 1062963873080770640) (lf 7231862348606289805445)) (node (lf 7181033515) (lf 9371729701549977747484) (lf 7181033515) (lf 7181033515)) (node (lf 8412670172896167502018) (lf 1130531059214909452) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 140747018076174) (lf 15638241477) (lf 15638241477))) (node (node (lf 11879440525) (lf 783712101566103580) (lf 9003074071839315427408) (lf 11879440525)) (node (lf 106114751766697) (lf 9371846801737359360040) (lf 106114751766697) (lf 106114751766697)) (node (lf 100344827939109294114947084) (lf 1130537657895387172) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1067481769849749676) (lf 1153051256911921172) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 172041) (lf 1008900880973791267) (lf 172041) (lf 172041)) (node (lf 100617327796375) (lf 7527136368864564609070) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653364884) (lf 1130534364192292972) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9372058511608756486326) (lf 936856480001851424) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 30239724216359) (lf 963880277192015907) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953559221) (lf 9371954895824997842998) (lf 12953559221) (lf 12953559221)) (node (lf 15101305037) (lf 1062946278210371592) (lf 15101305037) (lf 15101305037)) (node (lf 3522845) (lf 8781587017975575740452) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208417415) (lf 3309923) (lf 1153029269094957112) (lf 11208417415)) (node (lf 97318390292645) (lf 7822284264148849655836) (lf 97318390292645) (lf 97318390292645)) (node (lf 1646665) (lf 1130494775867523092) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 1153029266276384782) (lf 7986798631) (lf 7986798631))) (node (node (lf 3422724115) (lf 954870333855924252) (lf 3422724115) (lf 3422724115)) (node (lf 1482805) (lf 8264925065921484406828) (lf 1482805) (lf 1482805)) (node (lf 5436432399) (lf 138001864065092) (lf 5436432399) (lf 5436432399)) (node (lf 139654017630382) (lf 8781478923887937257494) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 85837127663780156267462668) (lf 1144021519413788718) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 3825655849) (lf 9371900848231422787630) (lf 3825655849) (lf 3825655849)) (node (lf 122609976533143) (lf 792714907404632072) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089211) (lf 1107999865461932064) (lf 2089211) (lf 2089211))) (node (node (lf 8486322024707362447522) (lf 1008918477656555596) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1581247) (lf 7822338331533634011208) (lf 1581247) (lf 1581247)) (node (lf 1827031) (lf 7674737322161552801800) (lf 1827031) (lf 1827031)) (node (lf 3506477) (lf 936845490657034278) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1335431) (lf 3506497) (lf 8781695105466144456742) (lf 1335431)) (node (lf 128104447402149) (lf 1144037461594194016) (lf 128104447402149) (lf 128104447402149)) (node (lf 141300197695665) (lf 16845766683) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892581) (lf 828739301008474124) (lf 1892581) (lf 1892581))) (node (node (lf 9887797121270128132100) (lf 3162487) (lf 8781541999571487998020) (lf 9887797121270128132100)) (node (lf 34637770711055) (lf 6641602578033813061672) (lf 34637770711055) (lf 34637770711055)) (node (lf 7047028745) (lf 1130538756467507222) (lf 7047028745) (lf 7047028745)) (node (lf 15638241449) (lf 7674584206371291693076) (lf 15638241449) (lf 15638241449))) (node (node (lf 117110136283269) (lf 900827139132686376) (lf 117110136283269) (lf 117110136283269)) (node (lf 103915996881045) (lf 7822320301741961707564) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510223433) (lf 140754334187576) (lf 6510223433) (lf 6510223433)) (node (lf 7852564533) (lf 140748494503968) (lf 7852564533) (lf 7852564533))) (node (node (lf 303139) (lf 954863182198366262) (lf 303139) (lf 303139)) (node (lf 516147) (lf 8265042163909842763828) (lf 516147) (lf 516147)) (node (lf 761931) (lf 882780298318970888) (lf 761931) (lf 761931)) (node (lf 17249067233) (lf 8781397866791225835556) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 4630683653) (lf 3539277) (lf 891820490170613828) (lf 4630683653)) (node (lf 128105521160329) (lf 7527046286976412385308) (lf 128105521160329) (lf 128105521160329)) (node (lf 97926681115943860034904130) (lf 1130517864806744072) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315726437) (lf 8781478918390379118604) (lf 7315726437) (lf 7315726437))) (node (node (lf 1171471) (lf 3359103) (lf 8707800060372300988486) (lf 1171471)) (node (lf 7010555477762724118670) (lf 8264952085320225423400) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1044949476249731208) (lf 17180131355) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 893005) (lf 8707745989688981749780) (lf 893005) (lf 893005))) (node (node (lf 3825393685) (lf 819749701120606252) (lf 3825393685) (lf 3825393685)) (node (lf 93694038668630720082395158) (lf 7527082325669036064814) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7852433477) (lf 1130531063778312272) (lf 7852433477) (lf 7852433477)) (node (lf 17114783987) (lf 134152230699040) (lf 17114783987) (lf 17114783987))) (node (node (lf 99517413531813) (lf 963877535526600768) (lf 99517413531813) (lf 99517413531813)) (node (lf 1126004373065187498) (lf 9371810780636921724982) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1810525) (lf 1153011673687425032) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 7674728330355460833316) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617368583) (lf 3473755) (lf 1071984266475061352) (lf 2617368583)) (node (lf 11745452171) (lf 7822230220953321111580) (lf 11745452171) (lf 11745452171)) (node (lf 8412670172895966150788) (lf 140754333827084) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 7231862345302922264590) (lf 15906676901) (lf 15906676901))) (node (node (lf 14027202703) (lf 819744752848519196) (lf 1153055658985029712) (lf 14027202703)) (node (lf 864788446912544936) (lf 7896161319033439420456) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 130305886871693) (lf 138000521805862) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523735143) (lf 1071939182068498454) (lf 8523735143) (lf 8523735143))) (node (node (lf 466977) (lf 1144008874291871788) (lf 466977) (lf 466977)) (node (lf 7010591510958326464662) (lf 9371810776238875213870) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 1130537662861443182) (lf 1761367) (lf 1761367)) (node (lf 17249001705) (lf 1098986069003108384) (lf 17249001705) (lf 17249001705))) (node (node (lf 56628540203047) (lf 1008916274136809507) (lf 56628540203047) (lf 56628540203047)) (node (lf 12685058205) (lf 8265042170506912530496) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 7305739390291907379208) (lf 14832738461) (lf 14832738461)) (node (lf 3309861) (lf 8707908128071660404772) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4899282953) (lf 3260777) (lf 8781541992974418231352) (lf 4899282953)) (node (lf 103915728511141) (lf 7527172387765978988572) (lf 103915728511141) (lf 103915728511141)) (node (lf 40136939708425) (lf 1130512368053829652) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 1153051256509267982) (lf 15638257863) (lf 15638257863))) (node (node (lf 14161191059) (lf 1008892084880695324) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864357) (lf 7527082324569524437036) (lf 64325255864357) (lf 64325255864357)) (node (lf 7449747471) (lf 138004279984232) (lf 7449747471) (lf 7449747471)) (node (lf 7449944145) (lf 8781541974282720559126) (lf 7449944145) (lf 7449944145))) (node (node (lf 103364630315148) (lf 900818892459933748) (lf 103364630315148) (lf 103364630315148)) (node (lf 4362543145) (lf 7084369478396991160372) (lf 4362543145) (lf 4362543145)) (node (lf 1108007568553951382) (lf 7674512142180183867400) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 208914994790460) (lf 140753058463776) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 1384489) (lf 1144026463994478659) (lf 1384489) (lf 1384489)) (node (lf 17114325175) (lf 8265096218100487585864) (lf 17114325175) (lf 17114325175)) (node (lf 12986944728738600452128) (lf 1153030365385375752) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3375413) (lf 1098975077242667046) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 548871) (lf 3424567) (lf 8560118003799113007142) (lf 548871)) (node (lf 57728185999399) (lf 1008922875703066708) (lf 57728185999399) (lf 57728185999399)) (node (lf 11806208975238779568160) (lf 7896161338824648720460) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 140752589668572) (lf 8707908112678497615880) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 13490266249) (lf 3408241) (lf 1153035866164822072) (lf 13490266249)) (node (lf 130304812884133) (lf 7822338307344378200092) (lf 130304812884133) (lf 130304812884133)) (node (lf 4899528713) (lf 1130537656821645332) (lf 4899528713) (lf 4899528713)) (node (lf 16577781959) (lf 828743699054985236) (lf 16577781959) (lf 16577781959))) (node (node (lf 1946329107) (lf 1144000075715338268) (lf 1946329107) (lf 1946329107)) (node (lf 93091568025198314593337380) (lf 7379517379178834346028) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12322920488879407022094) (lf 138005219508342) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 202317388120144) (lf 8781713111068560949270) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 12819030159) (lf 963869287243235380) (lf 12819030159) (lf 12819030159)) (node (lf 12953526455) (lf 8264961099116549947444) (lf 12953526455) (lf 12953526455)) (node (lf 5839167561) (lf 9076464691784659927048) (lf 5839167561) (lf 5839167561)) (node (lf 1720444884563640414) (lf 1099009158747635744) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1335443) (lf 3227973) (lf 1153052357631524902) (lf 1335443)) (node (lf 128105521160359) (lf 7379454319987958022172) (lf 128105521160359) (lf 128105521160359)) (node (lf 1153027620231119024) (lf 1130481580922486792) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925351) (lf 1107962482066194444) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835723) (lf 3342711) (lf 8707800059272789360708) (lf 112711552835723)) (node (lf 11142328850567594852366) (lf 7895981175048344272936) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912455614601) (lf 101158828113947) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960235) (lf 891809493175287828) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230220957683957892) (lf 954855490918711336) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759956) (lf 7896125292435443646508) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159329734856) (lf 1130534361507938372) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443547861) (lf 1044926379994693664) (lf 16443547861) (lf 16443547861))) (node (node (lf 1368227) (lf 900825483422728227) (lf 1368227) (lf 1368227)) (node (lf 11584834534455200006170) (lf 9371864822732938641460) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1827037) (lf 1071931485487104008) (lf 1827037) (lf 1827037)) (node (lf 3162371) (lf 1044931881579905060) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221568645) (lf 3162451) (lf 140750643134532) (lf 13221568645)) (node (lf 8560118009301034123400) (lf 6641611578635998052380) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 117111747322053) (lf 1130538755527983112) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693637) (lf 6051198666989325418510) (lf 7315693637) (lf 7315693637))) (node (node (lf 11745222795) (lf 3506559) (lf 9076861042636729712710) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 7379562412976084877352) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1053954476615417994) (lf 1130504672546062372) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7315497005) (lf 8560226080294565445652) (lf 7315497005) (lf 7315497005))) (node (node (lf 3825393673) (lf 900827139401121836) (lf 3825393673) (lf 3825393673)) (node (lf 101717107957927) (lf 7084369475098456277038) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470319301) (lf 1130538760359821392) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114783927) (lf 936849882931986464) (lf 17114783927) (lf 17114783927))) (node (node (lf 125906229502117) (lf 1144019866924638272) (lf 125906229502117) (lf 125906229502117)) (node (lf 532541) (lf 9371846809433940754486) (lf 532541) (lf 532541)) (node (lf 6241820749) (lf 8707610875103090622472) (lf 6241820749) (lf 6241820749)) (node (lf 3162383) (lf 8560181053094384680996) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9597689991) (lf 3408225) (lf 140753461706862) (lf 9597689991)) (node (lf 24741897609229) (lf 7379517370382741323804) (lf 24741897609229) (lf 24741897609229)) (node (lf 118210990497927) (lf 1130512367651176462) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449944167) (lf 8781388847497343172622) (lf 7449944167) (lf 7449944167))) (node (node (lf 96766553849992) (lf 900805692213452828) (lf 9003083094431732973676) (lf 96766553849992)) (node (lf 12282405043) (lf 9371954888128416448552) (lf 12282405043) (lf 12282405043)) (node (lf 130305886822541) (lf 1130531060959739942) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735087) (lf 1153011674626949142) (lf 8523735087) (lf 8523735087))) (node (node (lf 221195) (lf 954858784151855150) (lf 221195) (lf 221195)) (node (lf 9076653868811560468630) (lf 9371846805035894243374) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7986667543) (lf 140754334679156) (lf 7986667543) (lf 7986667543)) (node (lf 16443580601) (lf 1071965570347876384) (lf 16443580601) (lf 16443580601))) (node (node (lf 100617059377319) (lf 1144024269602144328) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362592303) (lf 9371864829330008408128) (lf 4362592303) (lf 4362592303)) (node (lf 778327) (lf 1153022668803866632) (lf 778327) (lf 778327)) (node (lf 3309863) (lf 1153051257985663012) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 7305793449980110340134) (lf 1106053)) (node (lf 57727112224777) (lf 1144030862041055299) (lf 57727112224777) (lf 57727112224777)) (node (lf 1441187619047669792) (lf 9371909871923351961676) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 827459) (lf 9076861008551869251592) (lf 827459) (lf 827459))) (node (node (lf 13624254603) (lf 3539313) (lf 9076861034940148318264) (lf 13624254603)) (node (lf 8707655931444491223180) (lf 7896161312436369653788) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535120437257) (lf 138000521674774) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274537) (lf 1062930883167911956) (lf 7047274537) (lf 7047274537))) (node (node (lf 46732801187861) (lf 783718705078321192) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 7379562415175108132908) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223437) (lf 1130517868027969592) (lf 6510223437) (lf 6510223437)) (node (lf 16577896691) (lf 96768029392928) (lf 16577896691) (lf 16577896691))) (node (node (lf 14899724430) (lf 1008913530995081268) (lf 14899724430) (lf 14899724430)) (node (lf 12416622761) (lf 7822284277342989189172) (lf 12416622761) (lf 12416622761)) (node (lf 712777) (lf 7674521149379438624776) (lf 712777) (lf 712777)) (node (lf 14093884494345342271550) (lf 140753998102560) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 872488965) (lf 3211591) (lf 936849889374634040) (lf 872488965)) (node (lf 128104984289445) (lf 8264898035527627112476) (lf 128104984289445) (lf 128104984289445)) (node (lf 614467) (lf 137997836353544) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 1153011673955860492) (lf 1990891) (lf 1990891))) (node (node (lf 11611119757) (lf 3375485) (lf 8781695121958818873412) (lf 11611119757)) (node (lf 105015240155303) (lf 7822203205952626606120) (lf 105015240155303) (lf 105015240155303)) (node (lf 128106595131529) (lf 108856349032475) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 1071953478270435348) (lf 16040943787) (lf 16040943787))) (node (node (lf 12282159251) (lf 963877533915988008) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 8265096202707324796972) (lf 1499191) (lf 1499191)) (node (lf 14430150867) (lf 1130517868967493702) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 101166881374240) (lf 2023543) (lf 2023543))) (node (node (lf 29140078370853) (lf 918839882200670272) (lf 29140078370853) (lf 29140078370853)) (node (lf 2056381) (lf 8265105214304626065460) (lf 2056381) (lf 2056381)) (node (lf 1827027) (lf 6125057697579801018376) (lf 1827027) (lf 1827027)) (node (lf 3350935) (lf 7305739405685070168100) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3490135) (lf 1071965574777389126) (lf 11074183301)) (node (lf 3020251147) (lf 7822203199355556839452) (lf 3020251147) (lf 3020251147)) (node (lf 125907571875973) (lf 1130504670935449612) (lf 125907571875973) (lf 125907571875973)) (node (lf 6778560549) (lf 936826793187606542) (lf 6778560549) (lf 6778560549))) (node (node (lf 11745222795) (lf 774708756574732316) (lf 8707908152260916215888) (lf 11745222795)) (node (lf 106114751783081) (lf 7822320299542938452008) (lf 106114751783081) (lf 106114751783081)) (node (lf 59928820162573) (lf 1130517866685792292) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307833233580) (lf 8781713109969049321492) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 3825475605) (lf 954857684640227372) (lf 3825475605) (lf 3825475605)) (node (lf 101717107859607) (lf 8264961095818015064110) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470204565) (lf 1130537662458789992) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310421687) (lf 1107986671322202144) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8412526037914533249156) (lf 954873077803057187) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4094009373) (lf 8265096208204882935862) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 882802293115224072) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 1153030367264423972) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134610055) (lf 3539297) (lf 7674728341350577111096) (lf 10134610055)) (node (lf 11068532857727317475340) (lf 9371765730346996776988) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1035937878814244998) (lf 1130534357884059662) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927751) (lf 1044931880103510030) (lf 7449927751) (lf 7449927751))) (node (node (lf 114361021612168) (lf 918841536836894748) (lf 1153055660998295662) (lf 114361021612168)) (node (lf 16308953267) (lf 7527055302971760164908) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898132620) (lf 1130538757541249062) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144045712696983726) (lf 7305739397988488773654) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 51129237020685) (lf 1008913530592428078) (lf 51129237020685) (lf 51129237020685)) (node (lf 3825655861) (lf 9371864819434403758126) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164807) (lf 666607513789169672) (lf 135804116164807) (lf 135804116164807)) (node (lf 135256306679992) (lf 1044949469739221024) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 100617059360903) (lf 963882476215304227) (lf 100617059360903) (lf 100617059360903)) (node (lf 8523341871) (lf 8265105220901695832128) (lf 8523341871) (lf 8523341871)) (node (lf 17114603743) (lf 8707745983091911983112) (lf 17114603743) (lf 17114603743)) (node (lf 3375405) (lf 828759099599945766) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 8781587019075087368230) (lf 1597573)) (node (lf 97318121824421) (lf 1144031964036055126) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115557171377) (lf 9371954912317672259668) (lf 106115557171377) (lf 106115557171377)) (node (lf 942147) (lf 6051171644292049518604) (lf 942147) (lf 942147))) (node (node (lf 1155085) (lf 3277173) (lf 7674737355146901635140) (lf 1155085)) (node (lf 1433647) (lf 9371909845535072895004) (lf 1433647) (lf 1433647)) (node (lf 7047094345) (lf 1130531059885998102) (lf 7047094345) (lf 7047094345)) (node (lf 15638257865) (lf 140747420729364) (lf 15638257865) (lf 15638257865))) (node (node (lf 99516339626117) (lf 864783498371137576) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973625493) (lf 8265006130714777223212) (lf 101716973625493) (lf 101716973625493)) (node (lf 794705) (lf 1130534360702631992) (lf 794705) (lf 794705)) (node (lf 9224480056519836713138) (lf 1044925280483049504) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 53330676293661) (lf 900819985864613942) (lf 53330676293661) (lf 53330676293661)) (node (lf 499763) (lf 7527172400960118521908) (lf 499763) (lf 499763)) (node (lf 794697) (lf 747672307484590088) (lf 794697) (lf 794697)) (node (lf 9445881521099733975230) (lf 7674593222366639472676) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2483134469) (lf 3391821) (lf 1098979475960266808) (lf 2483134469)) (node (lf 101716705222793) (lf 6715389547731715719196) (lf 101716705222793) (lf 101716705222793)) (node (lf 1663171) (lf 1130504670667014152) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 1044931879969292300) (lf 1990819) (lf 1990819))) (node (node (lf 112711552835717) (lf 3473789) (lf 1153051260133146692) (lf 112711552835717)) (node (lf 131403519221903) (lf 7379508369780556333096) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560226109437932765320) (lf 138004682096672) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742797) (lf 8781478922788425629716) (lf 7315742797) (lf 7315742797))) (node (node (lf 14429905047) (lf 1144021519011135528) (lf 14429905047) (lf 14429905047)) (node (lf 65424633258023) (lf 9371954890327439704108) (lf 65424633258023) (lf 65424633258023)) (node (lf 8929188018558074372242) (lf 1130537660177088582) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13798732086116386258998) (lf 127555160834080) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 88255274378863047984037892) (lf 954870336271843392) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1466539) (lf 7527136373262611120182) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 8560027915313891016712) (lf 2056403) (lf 2056403)) (node (lf 3547567) (lf 8781478931584518651940) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3359067) (lf 1071971072335528016) (lf 1006706695)) (node (lf 11745468587) (lf 6715425576528734748700) (lf 11745468587) (lf 11745468587)) (node (lf 7822338331541218279556) (lf 1130533258238197772) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241445) (lf 6125057700878335901710) (lf 15638241445) (lf 15638241445))) (node (node (lf 14026924173) (lf 878297595318222876) (lf 9076861048134287851600) (lf 14026924173)) (node (lf 11879686313) (lf 7822338313941447966760) (lf 11879686313) (lf 11879686313)) (node (lf 100344827939107644646129676) (lf 1130538757407031332) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307430383788) (lf 1153052356423565332) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 466965) (lf 1008900885470511148) (lf 466965) (lf 466965)) (node (lf 135801968418967) (lf 7822284274044454305838) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098995421161226388) (lf 1130537662727225452) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249001717) (lf 1044942872669356064) (lf 17249001717) (lf 17249001717))) (node (node (lf 56628003282983) (lf 963880282359513160) (lf 56628003282983) (lf 56628003282983)) (node (lf 12953559213) (lf 7527172407557188288576) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 1071953477465128968) (lf 15101304989) (lf 15101304989)) (node (lf 3195173) (lf 9002947946860493013028) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355901063) (lf 3342691) (lf 7674737348549831868472) (lf 13355901063)) (node (lf 97318390292621) (lf 7896071240443822080028) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120453701) (lf 138000521658388) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 1153049057485979662) (lf 6912794663) (lf 6912794663))) (node (node (lf 5570207763) (lf 963859940924637212) (lf 5570207763) (lf 5570207763)) (node (lf 31339638579237) (lf 9371729710346070769708) (lf 31339638579237) (lf 31339638579237)) (node (lf 7449747527) (lf 108863462883355) (lf 7449747527) (lf 7449747527)) (node (lf 1144045712696983726) (lf 1153022669743390742) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 103914386137229) (lf 819754099167117364) (lf 103914386137229) (lf 103914386137229)) (node (lf 35737953542185) (lf 8265105211006091182126) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804116066455) (lf 6789068426640514777096) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056435) (lf 140751447654432) (lf 2056435) (lf 2056435))) (node (node (lf 8486285992611741450374) (lf 1008918473160097859) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114341567) (lf 8265060189303468556360) (lf 17114341567) (lf 17114341567)) (node (lf 2089183) (lf 8560181037701221892104) (lf 2089183) (lf 2089183)) (node (lf 3359023) (lf 1044931881714122790) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597575) (lf 3522881) (lf 1153049059096592422) (lf 1597575)) (node (lf 101716705222823) (lf 1144037459110920259) (lf 101716705222823) (lf 101716705222823)) (node (lf 869299194305118384) (lf 138004682096667) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925349) (lf 882782497342226444) (lf 1925349) (lf 1925349))) (node (node (lf 10537246859) (lf 3211639) (lf 9002902928456405270596) (lf 10537246859)) (node (lf 61026049777679) (lf 6715389554328785485864) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455614661) (lf 140754333909014) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638012073) (lf 8781388850795878055956) (lf 15638012073) (lf 15638012073))) (node (node (lf 810733704834072708) (lf 918826688060915747) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 134702859460757) (lf 7896107278036934131756) (lf 134702859460757) (lf 134702859460757)) (node (lf 123709085556937) (lf 1130512371275055172) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852433461) (lf 96768163627040) (lf 7852433461) (lf 7852433461))) (node (node (lf 319523) (lf 1008906383028650038) (lf 319523) (lf 319523)) (node (lf 516139) (lf 9371846808334429126708) (lf 516139) (lf 516139)) (node (lf 761883) (lf 891787497707929608) (lf 761883) (lf 761883)) (node (lf 17249067201) (lf 1153012775078117412) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4630814725) (lf 3359055) (lf 936856486444400708) (lf 4630814725)) (node (lf 6789194545579406164104) (lf 7822194192156302082076) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 97926090784102505085681668) (lf 1130531058946473992) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852597349) (lf 1153022669072302092) (lf 7852597349) (lf 7852597349))) (node (node (lf 3154239499) (lf 3383707) (lf 1153035867104346182) (lf 3154239499)) (node (lf 8781505959783715651750) (lf 9371756729744811786280) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1663051) (lf 17181925408) (lf 1663051) (lf 1663051)) (node (lf 892973) (lf 8781532965983954173972) (lf 892973) (lf 892973))) (node (node (lf 188437) (lf 864785697394393132) (lf 188437) (lf 188437)) (node (lf 93696104730989123407855638) (lf 7822230230848925761582) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5704818709) (lf 1130533262801600592) (lf 5704818709) (lf 5704818709)) (node (lf 16577880279) (lf 135251742343200) (lf 16577880279) (lf 16577880279))) (node (node (lf 95119098552453) (lf 1008911880586788928) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548349) (lf 7527172402059630149686) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 792724803009429512) (lf 6510321749) (lf 6510321749)) (node (lf 3293449) (lf 8560172045895129923620) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764852231) (lf 3490139) (lf 140753059053672) (lf 4764852231)) (node (lf 15772016811) (lf 7896017197248293535772) (lf 15772016811) (lf 15772016811)) (node (lf 1630279) (lf 1130493675953225742) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 7305649321597894688782) (lf 16443547845) (lf 16443547845))) (node (node (lf 11879424137) (lf 864776894657355804) (lf 8781713156148537688168) (lf 11879424137)) (node (lf 1466419) (lf 8265096200508301541416) (lf 1466419) (lf 1466419)) (node (lf 121510062301381) (lf 1130504672680280102) (lf 121510062301381) (lf 121510062301381)) (node (lf 1040495) (lf 1107967979624333334) (lf 1040495) (lf 1040495))) (node (node (lf 466953) (lf 819750800632234030) (lf 466953) (lf 466953)) (node (lf 9076653869361651925158) (lf 7527172397661583638574) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839151175) (lf 1130538762373087342) (lf 5839151175) (lf 5839151175)) (node (lf 17249001657) (lf 1107993268392067104) (lf 17249001657) (lf 17249001657))) (node (node (lf 88859811120685952419553314) (lf 1008916274136809539) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12684992669) (lf 9371846814931498893376) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 7674674271766769500168) (lf 1826911) (lf 1826911)) (node (lf 3326245) (lf 8781695104366632828964) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740205152082650513412) (lf 3309929) (lf 1153030368606601272) (lf 9740205152082650513412)) (node (lf 97318390243469) (lf 7822320292945868685340) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416071) (lf 1130517865612050452) (lf 5436416071) (lf 5436416071)) (node (lf 15638257831) (lf 1153052356020912142) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013723795) (lf 1008895937198424092) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864341) (lf 7822230229749414133804) (lf 64325255864341) (lf 64325255864341)) (node (lf 7449665551) (lf 138004548419692) (lf 7449665551) (lf 7449665551)) (node (lf 7315726417) (lf 8781587010278994346006) (lf 7315726417) (lf 7315726417))) (node (node (lf 120956816359564) (lf 900818886352986164) (lf 120956816359564) (lf 120956816359564)) (node (lf 106115288719541) (lf 7379517383576880857140) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108003719927611542) (lf 8559955857719852957704) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 208914994659388) (lf 1071986461069115424) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 31338833174565) (lf 1144026468625399884) (lf 31338833174565) (lf 31338833174565)) (node (lf 1564847) (lf 9371900862525073948744) (lf 1564847) (lf 1564847)) (node (lf 141302345490641) (lf 8560226073697495678984) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391797) (lf 1107982276497424422) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p35186 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bda93bd1fd10f149d627f8fd4a4e70d4c7ec527182b63c52903c42b0c9614f42214581886a128c903457f8afe16bc2c0519580f24652937c52f0af91c3e387865f0c7149b629f844290e310cc4385269867649a23dfc8630f7d0d96343806d08e10d8e1b183b106c947be0ce91eea4d3067c934526b852e1bca3f1c0c30fc622843e452698cda01840f15267886a11aa196c07308dd0ca619683ab065149962e9917b8bda181244fc07922f51cd630d873510e622b444f5263878e0f4457c526182be05547434f49a4c2498c78b820b1e91498e10782111e2149866d18d9b041a365292fc1a50096072292ec0f9023d1b5e2e986048da71b5c30f86d2a4b709c492cc8b70fe7222c3f952578b62063a92ac66b0d29494e3ab8554a4a30934153524f8cc60742926c5490b75492e15388b1916222cc3fc52498752491e2f8818ea48b175491252438bae4892920c6bf222548fe1fc835ca46b187430f86eea23b447415347f1a46a1fc291ec65b22cd06de0ce803704d606da91dc0f9024948e60c780f9011a00aa91bd05520ae1be482952359166230289bd1370b75489e089922683f71a240fd52338f46182a8eec3f323b948c637191daa45b10cc916522f87ea107a916c5d30baa1172306c391084d182e30685a70c15204646483a710422042915c33f2453230c403c8a9100d489e2ed8180a44b17c43024893905e22b44495223835209640155221866a078a90fc3f3083d487614b86f0a437007431c42b5856a1e4c3775219885a019423152178fb6225e4418896a42b01440905213834e1a1431c47d780fe1f5c908c8ad0f79483e37a8878a41b095c15e520b9a320bec6435209916a212e454884aa40f011c22d47138c721ddc38985baa40b0e9c40a88bf1015480e0ce9173037548061f38408a3ff0f1c3be477b8b861dea220c42b088147f6455882ca3f73c3c79b82031e3d47e619a8ac0a3ef06740db51f5879a1df2388c7770e2147ce2158641091a11028f8c6f104ae0ef2388c7110b7547be17d8643007606e28f6c64109221a528f5c0f9024147a62fa8190a3cf17dc2018798a3cb176422384eaa37f0f9c8df51e387a21b1c3c051e18bfa10348efc86b10da20728ebc5ef23ad477612b82cb0585476e2e691d98d7a444a8ebc7750f420fdc3cc41298b4e063a091c5170dbe436a004c123002604a2001c0090006133404d4429834a011433083190462073a213c4290752109a8eac6ad098d474603b91d0a3a717f43c6910f10c9452e165914aa3a310d42bb868708e5473e32a8454a39b195c10e86a0a397069c1a7822703f1472632181b68a97069c10f834f03f1151e2a3854b0b7546860d3867f044607da003c007000246828e3c5d909dd4716395876ea3870b9c1af51c180a204928dfc3c7081946f64558878a37703e409c51b9878643fa3cdc7750f3546de14086d0a36b127c8cd51b38a5e16ea272c65b09ca11728d8d1ad0d291eb63d68898a35f31bc2dd51ada34e21ea8d5c66300a611628d4c8631051469e45687d6a34b19f48cd47df81f60ef23d7c7af0fbd468e04a802a85570abc15583bca343190434a916b088521564418854a33f16ec1d78184a33b10d4236519b886a11ba8cac4352329446e2f286df0a0e1e34421d11b1085466635386eca32f1dd40fd86850d121e6a8cac68b08dd464e34481f8a323069c0fd518f8df2413a8c6c51f0c09462e08c8113005546262ec8552a30f10d42395185909e17f28c1c4350d1611ca8c0c1a70d1607ea8bfc8270f8b22843e247ef8fde20fe45f883ea2fb22b4412517b8d1607e23d9c7b3108545e645987f0909f44444334809909e21b440451778bba45d61ec8182a2e720a443187dca2e30f5c8a2516f904a22b442940b98bba02e2880c61b2202208a8b6c69522d72094456887aa2d345748b3c6a70d9d459645e8702a2c7200445488b4a2c31a04376515f8c5218bc376515d8c3a187c376515b8f6a22e28acc0970d6645128abc6df229a455638288bd917a22fc4425153823a114c2ad5151a25a1afc45b870311131ecc444512d879e44b28a7d10f115d45362f586df0f0d452e1eb841ea29306a40d583bca28f17ac1f486df22834504205514584ae0a428a1c0bd031d450687d878ca1ff1b7c87f513f8fc222ac411512187ca448289ec7b9081544ee40b87cf91661f3a89cc7b9081144de080818c8fff22cc3ff5135886e10e42dd5133820a1c642aa513180ee11ba897c6bf04e144b62e8912b8d7e1e02894c2e7224f095c1ed83bca20f058c2e881708f73444440b47b187a21afc3818885110e1ee43d8883f11621e042cd9106a24b060c0bf83dd0249448e15383a3067d4486170833ea23f17443bf48718cbe116a37ac8ab0fc11bce37986270de9207e46484090f6f1edc40f47a98f5221c430d511da2321e3288dc88b1189446646287fb91161fea3fbc8bf0fed445e07c802aa22b14bc2aa51138e061e044439111916622c2887c8bf1179443604b8290a2170eac1af5109917a23143dc87b3115e210c3c091078b3a14121c5c38b220b0f5420f510387b60a32880c8ab10e143fe1f485eb0f1a43f620690fb917a22fc40a40b9817243e61ef81828f6b1ed43e950f78a2e10462f185fc881f10441ca840ea1eb058c2e283c5032e05c2879c6e30e0943c61b983e5081d) (ReplayFast.packedGroup 6 0x1c495747e38eea479a31ec079230111ce21991aa88df138c22c42b1876e0ecc1af413d827a3f1431e805f056111b6015862b03ed110e2978578827b49ec771813d0fc64af47d8413da4f63e9496c8f97027a11bc7d282071f6249ec23684a31f7a11d402e92c31d3a11cc06f81d51c56022c01c844301861f1c411446f827a49ec23684a31f7a11d47cb866d25ae47b474e887b115a209495e8fb1088600e471580df1f4911b67cb843524f63b8c034846d08de15c42ba862d0c3a1a0c7ea92bd1f621fa40fe92c925891fa609e866d086a49ec77180690fd239844408fbd092247b496b887b1d3a22b402180f9104a3f5c0154881886a49ec7718069199e011c22c85810bb216ec78a84c502a24a3c015461181f218423f4d27b1dc604f4336819f00d2017414f81e10fd2204c44091ed1f7a011c04482371f4920a624892d68fc7089444f4611818a00aa239d27b1dc647447ec813d0cda067c32092d51f623e9406c80df1cc238ac045803908e61574221882910c61f9c45281e50c220a5c14f87852539110e77180f924f6010c09e86410856110a239c13d0cda067c21a927b1dc601a423986831faa0a7c3f181e485630ac473041e38cda067c90781e2a37b03e494142b1a4f603647d2429580d6069c11082b103ed0a3e14783ad05293b8e9608ee29faf49ec021813d0c8210ac010808d1c5600e4221c443240e14e49418fd69fb701b48c3480f8b4a0e9c407885e9fa71a1c8cd48a1807a49b2418c06d0f931a0c8cd463da58a49ec9608ee3027a010c07c87c90c7618fc31e86411fae3f4c7de854f0866048422e84e509ce44923e4d2c11dc603e493d80691f4a04f47e28485252619ac21687e1040e3ec406f80d924e638ac7308463011620cc4188863114222943e480c31fb60754970875f0c223f623f0c66b0fc246f492a52ab8cb64aaa894c3f922511f4e3e983a7101f21b440752939f2e49ec03592931f894b9e34286eca5cb0bd40924fd180d608947e852e390261fa2970c2970f0a1b9c94ec6f31fa920b6103929c8fc3067c21687e1105a078c231832f25bf157409c52dd87fe063a96dc34707794a4e7d2822101b24a4a96cc0d91cc14b5e01e91ed22d649b28e9c5e523a54b561039221241f483c34a5293a52639828c9c1a706b6464a949c1a7252613fc0fb86851fa907e60d381f903ee0d1c1554fd1834e3f42936c42b0c8249b2926d13b080d216e216885a8a9b153492652d18856110a958c19f03c54a760cf866d256107ee03a81a706b607ea949c2b105664a4a44fc1a7113d216e2b28462909b169442688a910b5227e1a7889ea4eb023c2dd51318c7e49527e8c689253936d635485ba8ab71a9c366413da4ea156c23a8fd10cfa10d4898813d1fa21d9c7eb87611fb21c249688675033e49d42ad847500c2159c19d87391146220c3f281e303fa04fc74e92d51b6a01b496452d5827a3f443b08fd925a20cec33a819f00c21d9c7eb87090ace1ce445188830fca078c0fe92750cfa156c23a84931f7a4aa632a86a08ae715cc9545131a2623b8a969c43500ee15dc23852d19fa249d433e84350ab611d49688f968adf17642aa446b8cfa116e21a845a827b49d47e8867d0ab611d421a813d08b701b4237413da5a63e5c7d89275086a156c23a8fd11b6a4b5400780771dc60ccc2358fd90ace124c453813d1f7a3f5c74e86550a9e116a235d2d5003a003c6da8fd124ea19f421a855b08ea333c2498fbd0caa116c22c85d908d615bc2b9873f0b76130c31c446ba4ea10d47e8855b08ea11aa453c20500b219d445352d5a4ea156c23a91a51fa14b4e7e892750cfa10d42ad847525a301e423752cf8cf21a82966c23b0d4149d67e2855b08ea3f4424384791b6a3ef432a8fa50476036473086a10cf249d2965c64b0a861c823e3c8ab0f8d4b260218088901722fc40583a688d719f4235473b8d3a18e22adcfd10ab61cec7d892c900d2052c77152c99f62057c6da52a38c5e1bc2938c3f50311156e9388db51fa2156c94ac4350cfa12a4237528b834e227a453d2210e121ce445387e88ab749c46da8fd10e764a2a2abc5570b52156a945d28b1f894a060329280a5173ec494a8f97251619dc0328563066a4a8c9465295834e08a433f81f7252a3e92951c83310c6229439c870925454b1e1eb828aa58b3a74961c1511e294b060a28f14a4e715742b1927302714afe219845aa57b057478a52bb8bb605fa95cc61f0de14ade2da85b10af14ad61ec817ca5670eb415e52b18666078a955c433009a4aaa186c313061a0ef2940d28d250248860cf9220a2031a9488052af85624682956c34907794a069408832a557139c22c52a98ade16ea39ec73d0c714a9e02d928c914f204c4534873915a21cc30d52a5834e07e23d6c7ad10512276455889ca5473f5c3b18fdaa543067c02c92218cea488294fc6a70da14a761a881f8a53710ac0198442a5331a9c3785211812e03c239dc7691fb51cde90888248c231cec3088736a52f00cc9035295a5120ac4949cfd509fe3982948c19f0cee078a8e5c67f23954a3e07c8e9ca5174a2c7ec528d885a19cc2b18462a5171d747ed528985664682943c403250b17dc0c6428390fe1a5213bc28304ee0ef2941c31b02494a0643187e6a4ff16c4274527d8c7a1a5293dd2711b6949e634087550c5e)) (q (ReplayFast.packedGroup 6 0x21c270bc54f08b922ae31386cc90e3000c03588ab027a000c70b806b117e21c4714c00300d6460a70bc06b044222ae8c18fa281870fd421240038186000c72c48a38e561542061d1c901850a7633c92988187000c09e8fa300da13f48c386831f55000e001829d1c96392409e80c31c9617ec2578e5d0952397c03480df1c2e13340ae81511cb6391c8dd834d22360d4c0c78e690b4e16c42b184eb18190a768e480c3000612bc2548475027a3eec042808101be3c4c4518e290116133414e8ee1027a446c07c813907f6063c2d385b10bee13ac4fc89f5005621c434b809504c21bb221fc2f507250a7671480391d3622ac29f809b22fe10fa001c003018612cc14e8e631cbe392c7248069027a392c02384331f7a3b9472d80df02a2391c07c91bb069a063c2d885f71cce3992772c15d1c95395e8af8754853b030c00184b3027a0a7409e84f91e26395c770c1451dc1395e27c8871008e10cc03480df1cae03e48dd83fb031e16c42fb8fc91ccf1a9c37986ed055a18b48d14e5789f23c4c0a88e9a9c5b0eb40c1482da45a4892001c13d00da000c8f38e56800701b409e80031cc61bf47e08e669043018441640039f5e030c251806d027a473c00184fd230e1a0c77281451e31000e03680df086a000c02191bb01f20d340c791870b5e169c2d8862d005602541d6818324ba47ac18d8550800701b406f842b00ba067c27e8fdf230e1a0c74f8e2d007a20840458823104e00343e281070005473e06184a300da473c09e4fe990921f327e0c683230d3ebe06184a300da11d409e805d09fa3f7c8c386870d063fa47e08faf1f6d483e20191f38bee063a8f7c6410d29479e27e91870d063e727efc4fd230e1a0c7ef51d5a2fa21ec8f651cf89fa461c3418fc0a39b045408151cb8c7e1a528a9c03922a5472627c813ca357192c96840c3a356030c7258e49828a3922732c6ff1cc946ae3e380c3027a13e477081451e25465e02391938caa11628c0c18907f60ffc0f9514b87b2060288fc2e902053f363b385549f633ec47d04fcb8aa616d42754fc78b6218127dfc22100d622fa7d7c64111413e5622c84570cbe1552665c5f1031522ae7148f1302d63a6a451c5fb1e2521c627e84f91f95203e2a788708f8f01b48ce44fb80da228a27ac5f703210a7627c8fc682df131404a40f7999a16ea061d11f0082030c07640f5899a1102061c0f700d2447c009813907f603d406188a30086010409e818f0be23f3427c8e4a81ef447c00980f50186010c020813d01ee03b20b6c6510d4103de034813907f6228c0c78f130be23f3207ac0690186228c88f8047115604f2061d11f008e004c034813d1f5e3efc8a5813907f6030c07a8e5f1f7a22fc72c40f589f213f47e588bf1f45030e0218041008e00b409e80c31c2e397472384cd031e392c2d385b102d605fc2758a7c818713e427a84fb1f8e332c7148fbb1d363e54045842b22a6067c02e8823104e00343e387c501ee03d400180c302de05b414c829d101d3efe0348fbea29701a48ce4fbfa33a3efc7e3848d1f75447e03480891f5f01a409e914b1f5e467488f4faf80d2467411b8e5b09f23eba238c68308e1452e09e815d2295454e26691f2a29701a48ce8e4b09f23c4a7dfc48108ee3efa18fc31f0aa144c632d8458a25f19e4350879d22b9447e88f813c9f9b3f347de84f910da391c32a86530bf639742ab853f17f93f3672f8e9b1c5213f42fd816b1f962a0c43692bb0ca62ff42a08fcca243027c015511f9f4613e472c511b81f204e47ecc3fb248d3f5e2eb83dd03053f563ce860a9f931bfc7e44fc58bae05fa7dec4f909ee399a7d8cfa7040e3e4245fc2b311671a140fb48ab891611fc7dd48a98ec6109a453c68b08e1228e33e847083f3087c0fc48a18cda4b52445c5172235220e0d3919690ef0f44897446f886611ba43ac485226121b633c92cc90d70cd4453470f88661c3a431c19d239121862ec915282e3058c0b841b5833a06d20ddc19d037506e60ce81b882e7058c0b9417582c605d221ec42b087910fe215843e888b10ac222485f86d644820f2c19f03c9118e216846283c3067c0f041df833e077a410c49111411f5641087d4908f21b4423484590da21aa41dc86d1089204e436883a8f83204c3e047a790c61e9a3d5c8630f5520ce43188329073222c41c47ed91161fb2400c8a910011fae45487ea901b22cc40643a791660e9a41bc8b3106d212645f8848900722fc401485d9106228a296c8ab0a590036455800c8c3721dc30d485990ea186a2d2c8610b49215e42e85a49093215c2d2484790be1692406c8590b4914b6423852c8f4f212429643a7901a0e9a006c7a700191eae3d5800c9f4b01949484365886a0d927cbc487254d0cb621a832c9e2b069492741b78c9206da771c43723a93a7610691ee82530fd40944e6187e6452a272c43309c938ae21991ce8a9701d42a54ccf8cfe473238bc7770e2d098e0d482628f2b1dd43ca47978eea1e5a3ccc7750f3107de0d381f683eb069c0fa44c7886e131a0e8c1a503a1073e0d281ce839706940e541cd834a07320f9c1a703e5115e219845688bb10cc22e46b18ef21ac2238c43508e10bce0d582f28a6f10e429b41c9834a0722456c3d3223d1166219845888ab10cc22a48a580ea464a440c68725a5209603a91ca8fd3) (q (ReplayFast.packedGroup 6 0xf9419e88198816201c40c53f18bb6024c04685bb075e060a9f7c5c526714fb608e8faea7d704c409a802aa7d310cc21b84e8a7cf17049ca53e587f617d409b818ca7c712f425a867d230d4f861f786e7223909ce1fd8133031109be139839904dd4f7e8528dff08fa42ea9eec6a9098d4d861e1939c83d30eb41d481e926c14f6e6dc8fdd04123e6a162c7450be61e5a160c2c507660b029ecc09701d14f5e0f38362a7ab079c15882bea7a7195c0e853d18d8214449c953cf8dce0a9a9e6d0fb0f154f2e058817ea7931a240fa53c780e207ca9e2c24d0d82026413853c3849a075415153c185ee202a884c6df22114efe1f982d3083d459635e851b22c94ef632e81cca777174435f93a50f014d560829354a7730f3c2e3871f0faa22ec9cd52298b9a1e023c7d2290f1d4ede1c68422a76b01d40f9531b87224c6a9d9cfad20ca4ec632e81caa2c706bc1269346860f458c18353af8ba64c829d6d12d275722bc9d4d10f274f0fb49af53a5849a22bc45b87f70fe62224151826d2747080c38047f58fea1ed40ba53a1816245da9cfc5c10d82146c9ca539d849a09c29cdc6c70b9a1e0a9ccc6bf27254e5e2f7879d0c0d478e2e691e2a72b130426a47078a221c1a9c9c3e90dbe17ac8b25391a47e22ba9c7c409102a48fe887935e83df07bc91f47ab8f5621629c6c3e90f154d7e2f5935ea7170f3438f877ea713148c2ea8604a70702ac9c1538786ee10229c2c1bd06454e0e050802aa7030b9c193537fa2721dfa9bec2e126d54dee20493798f721e02404c809067d4dde36f9164a6eb1af426093738f024dc698984d2a6df0cfc9b6d2290f154dae38f9337879a4cdc3bf53698d0a07d29aec3df26b94d9e2918604a6cb17bc30241038a62040a9b1c2011fed4d8606582bca6bf1b7c3c6535d8bae4c429adc3d30ba21acc3c05359837a0c92994c3d705964ca29abc52f0af54d5638c8326a6a702bc0be5351898214129a7cfc709dd4d360828328a6971b848b253098c424c22884d1090f1945968b2878c9caf1a0472b534987e20e1c20f53478d7e44b492cd25904d9204639982e110214d161f8838708454c7e1ff931ea6871a1c93353419086140299fc5eb267b130499a533b8dce1e3299cc10902e14cde8b18308a66b1e344218504a6670edc14653318a5e1542997c3b305194cb61fb87a108494cae08d81809027204c463481190221e3a994c3f308494c9e399878aa64b1e8c98e532385c2202a990c5ed0c0d171e1e485c70132043c0ba531f819a491a98ec5d30c0d4c6e16d84268c1b0b6c3d1860ca633033416147cba2ba4b3a0b0c7cb02c14c5e41c87d0a62b1a1c22d5313902622e2988c0af03051f2e3e787caa61f0a2c986c25b0d994c2e0289130a61318bc366510587e20dfc8825307809e0722982c1e705794c0e32b81caa603175c8ba52ff8396072430e800f03ed4bf62eb8182a5f701dc8ce52f98cae01140e644fb895213ea97bc03f236245cc903511780de445a97ac0fd00554bce33b81e09c5301c471452f18c8600c43de87bb234e1bd443181b91c960f2412692eaa5df17d40c652ed80b201fa975c66d00b2392c95882e107d60e9c3fc82a6a5d317bc3cb52e580e61f228d5c54323554b863d98856916701c445952d98cda1a52935d26b03c14b5e33691eca43b48740f052a38c524a8a8f7c49523dd49ee331927aa49f013c9274e5b8c9e396a96ac5f5031d4b4e03a834f25494b16027831d03920f7c92e52c3809e198419081cea583013422b45758aea461a95ec66300a61172957c26307794a9e3578262a53b199c34a5293805e01fa948c02f00ae01fa947c0f9062e0492941c22b0632073a93dc053257d49ce8fe885a85071efc141526d8caa12ac237480f80a2203a237c04d08dd3c2610e8f08a49f08cc32b91e7862e073a8d8c2fd2361473e03b91a4a393193c22051a38cfa468a8d8c64d037103d632780f49f0712ac35046b189861ac2415c2e706c11f0641587c100fd390e33881e09c1f390c707815b1f05468e252832ca30719f4350517f84fa0c440e4511b8d1607da874c275077943860358088801b00343e1809c9fcb00fc23d8fe50371435e17383f906c1431e1ed9144a16b02cc276508f80d20222831c235008a01ac78450238cae07327f2d1a710f649527efc03f0c9e3ef417d8fc990561ebc0dc4e439c86418a7dec53f25a13ebe39585569f57193c8fb917325a13c2633f8657254a07dc0e7912903993b9633181ce9dc30f5c20f8ed387660a4274dc6630399390e7218ed302a23e0a73dc27f039939a602281c89ccf19b4732ce9d0c8646c2721c0d91cf6010c7328f091c86431c07284f921ad390e0348f8301ca390c044823702ba423a72fd1a70371390e86b80d91cf611d425184a921c2390c72f4e65828a3e0a731c06d2529397e8118fbf09fa43a272ec3fb077939662ee81809c87435c85a8e5920c61904336869510f645f48a980df1c85396e01f92d1037214e49724e5983fa080c10390631fca423c0228f8302a23b4c18b80df01b207247218e7b04ca00e404584cd22a645fc04e4e4b8cda08240f044f3874e201419f44ed89da16ac2794e2985761a148c848b3857622ca438c3fb06c1216e031885a800721c47148e5f000604f47de8fbf1cb1392634481f69c8f097c31c4871a392) (ReplayFast.packedGroup 6 0x25ca9c554b91761e0aaa4c18d00de063aaa3c3db022e02d40be5545915e443c9934e4d9e3e393414f8f3aaa8730d4679821119f9546e33d879a9b97546c6e555419a3a354c1068cd8aa7f54fc10582051e1954fe6cb81ff1b2905861e98161220d54f618783bcaa7740346e5820b1f3d54e63da945eaa6f07541ba8dc0aa6b0b9ca99c74706bd54363d2950caa631af45f2552f8ec60912a96c069027154ae0e39332aa5301ac952552787ea0e2aa92c53d20e9548e1be8932aa4302d4145551f8e9a04dc1b054a78bb6529aa8ec815221e4ceaa8dcdbd0406382aa46c2e729f644a43bb948caa330f1487f549d820a5272150c2a107460cf2a8bc37d06e62b12a8ad2170e41220e2fb84031105448e2fb87e328c606340c786d90e5e04ac05e9122aa270f1c3bf55118ea61e6aa87c5e9290154363798f8aa91b0b9c89483f90ef25232a85c6810ea9542604b8292aa0f0ecc1495505817a0a8299dc5eb2675540e2d485b509e154060d594cca9ff456ca2f50c7a2221f3c2e8945f0f02025c35990c6a9fb0f1c87f54dd8ef25372a7dc3db038e1ca419245a38b460a8aa7cc6bf049a09b2a4bc403292d53de0de8240a9eb17443c054f3a2221e02a77c2e9224d03462e883d329de05c2067c0d1019d53c60ea8ffaa9df456c45654ed8fe61f42a75c0bd09e953a603a81f6a9cf1edc8df54e58222045c01554b58bb252d2a71d3eb0319538609c818c9107220c03891f2a9bf1a7c81152b98c3a4ae2a6ec25b0779536e0ea83711fdd391e1db83ad1c8d53661db83ad0649033e067802aa26f063489b8138a9af17243c047ad8f5a46aaa6ac325064e013c0e654d392ae256c31c54d18d7e2ca2a67c5cd0ba22a2aa66c2e90055532e0ff943ea927176422394930aa1527638c832a8ea31d44a4e4e47a292391c1de54c98096408aa60c3e72981531e03892a4a98b44ec20754c384960a4aa60c3e5169d0bae17583bca917522c19554b1877a452412d8638a84f0f6ca585015a84e4052a5fc021027152f635e8f849fb712f47ed84b2a97737547fc94b980d607caa5bc3a3054552d622384e8a863518ca1887e2a967071414754b1851a52be18583bca95b224439054ab8bee100c3cd54a98d7e3ce2895c5c92255529e08d8184a94b0c5c14754a3878e48a2a50c6eb0c71527e1858292a93b1d3c31c54718bb651c2a4dc3e52279526645681050e32155aa4bc0bd23e51ac637486b0a92b1d1ca3142c787fe0b1a73dc04b1cf54cae1ee932aa92716d427452298d7a48a2a48c4470aad523e1be840ea91b18e43a081f106bd522e1db8292a9131afc83247418e821d2c31c487185ce21c2a43c3dd030152161f7934aa68f0f4c9a3548388f651629fbc3c727ed4c5e1e793169fcb193c7f2548187de4ceaa32c3f528c951fe31f940ca8971934a2553e78a1e4f9a9f7c19527dd4ce61e59338a5af081c96b535987b64d627c1c6551f0503d601b80f49f5700fc7d54fbd807a3ef23d3c4310f4d14b6218852ca8fb0f3c9fd532787da4c9aa2fc3d328bd472601f91c8a83b088ca0e52f380ca4bca0f4c2d103d14ff633093fca71717249c5529789264a5a8d5c03d235515d63418574a7370f449cd531187be4c42995c5db265545fe115917ea8f70fd492351f5a27247d270bc65f1c2d3a6e0298e9aa5f308d497c5197895e465a453c079114d3c560298f14a8f31704a3bc51b0bf94fee2e793faa8eb17c430354738b9e102c89d93faa6ef179428b9376a8e306040c1808d23154d561e985d10f9e44440b89355115951be2e4810b07a605c2993c5e9264d51b62f783fd0f2d51ae3958554a8d31d1c1b045a3a21e1e343c485a3066e202aa33c403031d519616c8424a60b0fe498254638bee100c3cb5461876e0eac0de828ca6670f6c9998324a8bf17440b947438bba060a39ec7430e7913d620184f4a8bb1b9c5b1545b808a08b49de54598cd6190492a803310f621e48be91fd25a20d0e2c4941486830d0c1ce8340a8af0e6c42b4e4b80b2392a72dd17d234e396a70bc0511c2d515625680470111514e257846aa8a300fc32792d0a89f01a48dd544d8d061bb2a25c30303715126007919aa88f111c25e544589c21b32a1fc64f287d3f26327803f1f91510e05986cca87f00fca1f4fc9a3560c0c7e4521d8cee019437a921ca3ef00fc32791f6a8830874144521b803e486aa1fc44122e647daa07c4ab281d50f614b81e0a87719042205439893e50da8c2d1850f0150de27084728513012c144543580a64ef2965c04901d11eb63d692caa8671a1415992988513197414481cca30719448c154318d021bc29dec281277950be32b822f0d4150b6327803f0faf1f5c8fb542b840201faa14c075069e07ca941d283039e0c5c2aa5427840604f2a12c5d107a61e0288dc0792235508e3419298a8431d142bc540b8cb6011c256940aa83f188c31886d0a83b19fc0b6541b89464b928efd1df21ed506633c86eca82f014492e51ada35a5032a0ac05b08c5504e3539212a82310cc21a84b8a81f196ca05540d8cd21a52a05c4e108b150262b18a04a80f189c36a5405866a2ad2a01d20308811f063e08440a80319fc0fb53ff82360e4a9fec31903954fee04c8172a62f143c2e0809902e64c5c9f353f98cb619642a853f78b8644f43c053f58bea1d3409b857ca7e7)))) (q (q (ReplayFast.packedGroup 6 0x3742b35c5b50b561552b1bd637118d38862688e20acbf0694b2f56699b6236cc67e8c3504123372b33c3e923a5487e1ea921eab2b004c17481152b29529e1ee94a6a39b14c48e656659b323cdc1048f1eacc753940c05661878a05cab2fc1a905191eae1e387aaacbb197436a565b8ca6195c19256598caa4afa9b6c3ed068b4db41a256578b262a4ab2ac59316e9594e2c9858d17d159461f49574a917014ca455473879e51cab27c59315c15936a6c8292ac970f74a808327064a0694a72564983f615e28a0c1a52281591e22c80150c715916056802aa39b0ba48e656438c4a18cc36a54078c3a501ab20c115005558fea5584032c7b22040c654b187b652c2b1dc3a90f3552be04380eea283069c11f50078f9e51f27d9c65b08a93e661fe874f228136de2688b1a9b670c44a574daf9b6e3e646d98203041e36ba7cccdb70422081c6d74db39b6608247c94db79b6e3e640ff820b1b5d3e6680382011bc136de7d98f99040a36daa45c3db009a0144a4554cd87ba4524a6683bcac7301b40775637908a17f2b1ac7b9081d55d61e395752a251d0e0588742a97f0064a5f55bb8bb64c42391c7232b7558ce9ce87f129014fee04c86c127f54f0e37093c2ac6306bc74c53bb8dc20f3c9dd562f9d364ec4afbd25f09d953d61e987cf2222517ca7a80972bed09de13b80c2a29f52048a79228ac5b497c983817cac5719448b356298bb6060ab13c38903ce0ac498255bd86ae0ef2a90d5bd158a2af41b58aca837f06fca90555d8bb6154a38ac403292a0b1409c435786ae1c5240cc3e5103109dea3183d92aba100c2fb818d06a6552490787e30eea1c541de809104ee05f416291baa3e7100ca6391f28e2b03fc38a5625975616245d747158e2a0bcab11c3c3271d5476a8e8408ac431964396561f8e321dca9d9c1af27654c9e40f9326a67b0fb42f586df267958761e3836b2716538e3dc9200a233446415244218bea538a1f8c3f10841586e33686710e01586688795b6ac2f0f1c3c056159ba612146e847138d0e1c4ab09c24d07920e9a061c3d901851e0e1e68782ac2300440108124ac1f4444914560da222582e3be9609a2f20e9c17c826c85ef1afc1e8911105ee581e2cf878085ef09341e89179074e0bdca7c55c3a2ba156aa68c6bd29a153161bc94c52671441e78895c3220d20661b58818ac0b197436656038212047c74256019e723cec37c8f36abff0e2479755fd8e8a49baafdc7470f3557e61b7833eabef1acc147532387d64c8a8a0c2ef06bd1c5e1f491408a6b14d438b478f87da1e3c1a253f385c24fcaafac5530aaa1c9c22c53f386d64fcaaf9c62d0c661bb2af8c71f0b92043499b55ef86de0c12a23c69f288d57b69f28bee90bf441c456810510bd57ae1e69228ab8357048ad938aabd317d493755e786f2493499c55e5834a069c12055e38de6419aae5c3cd21fd10861c3842085bf0e8c16f95caabc31b7c3718b7aabbf06fc05b828eabbb187437755db825a48aaaecc3e507d22f52aebc38906bd57563f182b7241d54461fe9510aba719f431c554b87f6552a9fdd39d29da4feaae8c69f048d573e1fe87472b9b1e7c3cb485f8e32445215cc3d310bd024615c8090ab970d7c0e982a2a4570fb4399922b264d0aa6145865d0551572632b81ce855301140e742a585520e7c15255c78cae0a3a42fc7cf2222441c17f88ac9033206442f55c58e4e1c8c37455c3860622b2ae0c3cb0b96043c0b8536b8ba2043c9b5515987a617443e7911122b156fe021811ea2b3517c8ac87809dcb014c77255bdab7a2e1c1bb8bbaab7b0db41b88b92ab771c9c31c4dc18ba20f4c6e0945eab7310e42198550ab6f0fa49af54a1878609b2374c6e9294156d609984f4ab670f0c13855b1801e0482ad7c327009e0c928c4c453023a4622ad6c5d909e216d42ac55ab8dbe2882ad4c6df1efd545ea8b8bbb06ea2b2aad3c5af032156961f28406ab47163c5f7534d8e324d32ad0c6570ca60ca2acfc52f2b3b111c8c441ef826607baacdc6590d9d566603a82c0ab2f40cc7d0826b1c65565619195830399564e32e86ceab2314bcac7c5d9088e1542ac6c6270d9d562e099812f0055562695380750579561e2ec911485d71ddc17552a785860af434292a4a36717648d94d979b46365c1018d94812302449534ea183aa3a82ac2c3c30819547e1fd951e93eb27d44fc802aab070c8c3308326ab030fec1af557f80ee04e2abed3e5177539761738e5caaf70c941de81ad049609b2abcc0430241559eab387808b470fbc3fb85a28f570fa420641db83ba076c3d555778f3e5252abac7b9081955ce3d28f40aae31ee4456556f899647229e7c3ef279d55b637187b0aad70fd40c755698bb213a2ab3c59b0f19552e2fa8137032121de1f583ef17a91f463e887f310ed37161068ff69b831f54aa54daf9b8236bc1068dc4aacb16dc2d68552aac317dc89a551b8cf2546a9b1c38f26b13e9e12b82c905193e462e595609b6336c47d393631ba536c66d88209041e3e4299ac5eb2669558e2e583c52ac3042c0b8532fa65e10826dfcdd9200208047d64db19b62080c6df555f8c5618c4376555d87ea108aaadc6850ddd55661e99106aaaf0754796554faa9e1bb2aaac7e32aa71d7ca5555518dbe3e2aaa7c7790d4e509aaa6c47b1be9431e1e990c6aa73) (ReplayFast.packedGroup 6 0x18678886bf0d7a362c0ec869d0caa195c34d863b0ec21d6433d875d091611e486e8f210e9a54a480990291f3e220403680e123461f244d38e2f1cd63b9c0308feb00720ccc14f8671088a44fc0f24f2188f218ec27d96b924064332788c1d90d3a195432886570ec219ec3ae90b72d5611e403592a521921d3427d4d8b83b219543b0875d20ea124c6f381d90eba1d8432a907508f21a6c33d96b4976b05146c54ac79e223c841008d9a93ab41b42498ddc837700fc0dd49a79f8614f47f646dda06e14f48154603880606320ecc6030d3a195432886570d3618ec3b087590cf61d74b5989a713aa076455b940306e22dfa0ecc9d50eba19ec3ac87610d36195c32886550d3a180cb5989a7078e18ec3978ac706ee076483a909521223ee41f4842b0e361af435a819d270e472440a8823221e1ea436e8788958f2b041b5907521223ee435e86bf287d07664ea875d0cf61d643b0869b0cae194432a869d0c065acc4d3863b06ee40ec83a909521223ee4215871b0d7a1ad40ce91c910461ea45da900d03b22b1c2ae96bc976b531c94593c91ce641fc15984ff21252b1e10086771bce13ec83f49d58eba19ec3ac87610d36195c32886550d3a180cb5989a70c761d1c56389d515aa0ddc81d90912a4a1af45ff969b17f12756397875d0eb21d8431d869b0cae194432a869d0cf6180cb5989a70e9a2b1c1e383e9176a2b444ea89d906ee4e1c83a909521223ee440a871b0d7a1ad488791c90f12208c36e87a8976b1d7433d87590ec21a6c32b86510caa1a7430196b3134e0fa4397863b158e0f1c2f4938d1182232488887b727164e1c567927f0b1a2b4a563cab706fa500a4d3c6210c762e2c56387470c3e18ec4d38bdf22ba1b7c7f582fd21dd269e5ef89a9134e41d484a90911f721c6c35e86b52392208c3d486dd0dda424a563c9a9158e2e2c4d38bb506da41d484a90911f72549438d86bd0d6a2f645eb91c90bb2208c2a887a90a5e07643aa91f320195ace31d96c32d665b22b65d31f0de15b265da8ac705ea0dd4a0156c787b602cc14956b3958e1d341738bdb29f60c9458796b30d7e4324b558565114a3c2ab61c2f50c76500c1b9837d2d855b16460911128495b0e3978ac10e9a1d1c1738ad115aa0c949e683dd0326289aa01d07521223ee435e86bf007e500ab60c7cf2d7f219c87b56bdad7a1d343a38c02ad7b2f0c3a28bc6a79b0fa42f493cd0f555aee2ea9396aa4b549484a56b788f2124cb5b5637ac6e4e32b5cc6550cae3f0c7e7849309f636f2b5bcde72d6b116c83f56b387520eac44088a706b95a9e2e985509b8707fc6e1569f9b9e11e46e85629ad3e37ca997d32f1b7a07fc6f3532faa7637cc45384791bf943b61ec9628a1ab16d42d585509f37435429e90a69c9339246dc8de303fe371a724ce49041608147cd4e499f6a080480446038eba1d84213875d0ec2195c32890ed0c065a9c7088e492d5540a601f81ff265e40a43ee853d2d5f46a4222532f837607fc17e9028a0273f3c80981ff20fd180e3ae869b0eb2195c32886550c064cbab4dc5d90aa216d4ab480e309e1180e35f96a10c065abc590858d0b262c7cb4d8b1cad6317642a856af8b2e16542c78b2f2d362cca901c03f0a7a0bf4901569f9f86082c83a532f8caa194432b869b0ec21d643ae969f0d7a1afc997842724fe0b64592859516354cbe35f86bd2d5e4cbc2cb8b1aad5f5344997c2d9265d437609e90ab21ba5abc01f853d2407480c22256af827a437417e9086ad5b0374a3d569f8eba1d84328969ead5742447f381ff20495aa60ae8f70ad4f3f9c1059090ad3b229c3a6928a9c931a7403582d31c9143b634e86550ca2195c34d87610eb21d74b4e90ed0c07148c30155b1803656c2997c3d7265d5a8eb5196a582be124c83a56a39be6379c23c814b1bfa22046c950ed8eba1d643b0869b0cae194432a869d2d3a43b435f96a30b2643b435f96a32d422a84552858b0bb24cc455356a395525a8605982d9051d45ce8b98444ad3b5a74b5086bd21db43b48488fe7216e4bdc23c90c91102052c78556a1959a165c56c569dad3a2b3435e90b721223f9c97b90ecad3b49fcb4e86bd2d3f3e140ae9090ad3b165456b527f8ba65a72301c5d524fe180ab4ec5510b5e181ab4dc5d926613f3e7e784791f8510861fa8420a3eb0f0435f91f4a93f174c88a53f987b60edca4f4db5a7f21b343bc8db4abb70b84aed5699878e1afc9bc9584ad2f145c36f90f70e062224434538f87d24e3ab4ac67d24cd5a4e34b84b2aa6b01c4a005079a0f21254244903ca99f0e0ca9a46b184be1ac2a32c5c3299d4cee1f7933aa89700eca2553ef87ae519229ac3cb27dd0bc617885348aeb01dc2ba52eb84124baa978c20925e11f8603287e090230fb4408461180de18428c2c5c323095a461f68b46ad030f14b40552b8ca654aab47c74d0af15a3689d91bea5eb1cacadc93ed11464bd42ab56418e561134b208554ad170fa41f383e516a15a264078322ad0f0f443bf5685879e05caa79c3c729e55a0e2c58591140911b60d3846cad0349340b9567fa2b6478a886d35528be0edc886567d90ce17f2b3dc68b0c7159e64528578acef159c60356759bb611ec6ee5079a08211f48255071a0e211f483c5673a916115ab38c78122220fa4b37c817081159b66e98dcf08f6)) (q (ReplayFast.packedGroup 6 0x311c3ae8c488e731de43bb84352ba50c8633a9087000e07f43468247271a40a46198c390c8249e461d90750002017461391d1188e0cd419092d908ea43249728c428643001c62386410cda07f43bb887b10f245f444e92210aba1ce43848491105231149688c290cc20c82910c077000e4e1c8c35075800e49e461d866d03fa1ddc3ba92d710f21bd491092b1188e0cbc83a5279800e07f47e7864108f601944508c470cda1dd443c86f523fa07849588463052e0cbc2ae9279188613fc27b8c2701ba30f2190c53906421cb29c6c67502be4e32a0dc2b70de5500e03787e0a71b4e34003868d048e19d4619800720fe07f42429281188e1a04935538da0fe001c3468247205230ec9c3c68324d74324621502982be19d600386751a1641fc9358d0d0cfa1a0c12390291a2132a60ad8ca8a4d719d4685907f24d61a64688526b8cea342c83f8007186e337c02c81fd0d1a12249358246a65f01643ba88790dea078414b86f31a2e13fc06e8c62a4d719943ba8cef1a2a1be468b927d10f21bd493546758cea34349978d11000e30dc0fe9482a65f08bc67952f38dbe2d9a8f7c7752abd19d63bc8777034a10d433a8d110cae574a33accdf034a421c0038c3700b24bcc68d84350d1a091c33a86832053345c37c8cef1a2919d63208675000e30dc2158059033e07f43bc87770eea069431c865d0cc2345468c91ef0e1221ec43c88730dea1a940f090291a2d4bce21a81fd0ef216e43bb85b30b5a1dd444085770d0e1c4c23a87550c761a7419781e31a214b2e37c8d16a4ff13442204cef8ef233ba90cc779242f1dd4a2650c98ef21be46208cef8502564a64ec7331a3633bc1998c9c846308c461c84871a3d08c623c8493187508b62428d0c800f421c1188007219208b48b9c49119e908c61dd822d22e6001c23a80450cc616041188881219208d41d7849719f6502c2378291238a07428b9c22d000e45cc86452038e9215e28f9c5b3076a43728b9c48519f144fe24284911a3d437606d818ea19308d41168cfc800f08d4116800719f9421e2d983b50319001e0fe821b045a08c400390c8a0eb1a1c2bb875498c333940328d2e83bf16cc1da818e800f1bd41da83b919ba33cc3368821191e421c43d917d20ea0d7c683833524423e940ef805d19f231843ba800719ea128ca0d8bc7219b1b9c6804007800201144148007240e31dc29c8d05064248ea83ac6f519e6421c43d917d1042323c8fe87790b7216cc2d681a5219a33e421a868711021c4c83f84a70cba198467a8cfb19fe41d468250cd8eea4bcc7d287dd052e0cbc2ae92791a0213fc27b8c6101b633ea843c1a5210d4326118822d043608d40fe81a510f233f466e8cf3210f421c683866d239634143bc92d719ea49f43878cff0d02502c84acd010dfa33ea843c66d0d2a49f43208cff19ea41fca058cfb25021bf467c86831a0141fe3bc8777034a10cc3318638a0eb191429e84cb087940a614b86f6a02719ac3368ce2a023190431f8d289fdb146c35e91849f9f190423d92549e4314f432587209e23158c33987389e1b107416e4f019b2e083c1048f0c9def010c9654eed87ce10341cc82a69ceb1b848e94e7387a21afc8c241d983b23bda735c3f72b9938e62f883f5031938be1ed912729ba1bc26c9c06925911f667358e731bf900de3ae87611e2200dc23a87d9208e08ecb5147d98eba3c4401b8475092611e43ec88811bfa08ec73a47d98eba1a6c78884930296364c11d8eec806f00dc788875d0fb23b9c11d9059006e1d743ec8ee71e2208ec23f8e2e8fb31a6c3ae803708ea22040a58f010932514c6c94037a4da3c443ae8f21047638e47908f11046a08ec3ae87d9006e3eb23eccf21232e1324a058f1104761d743ac869b03fa3f3c83491b10fb21f14832826b01b602740458e709f9f3c4411a823b0eba3eb27e1c08b01393c863ae869b02be05746d64f1188ea018477bc67b0d413b9e7738487093242fa773ce0508fe37f26ded53b040a07fc6de4e75a0a211e48234e738926428a735c479090e37ca71fc0b109d938bea29905090a307fc800469b8d361d843ae80610cf621446f38e2f095e1a82717c23b207521463ae876110a13856018942a9b1709fc74d49a784fe5322426c84d0ad91a6e3ae87610d36379c428c15b1ea11a6e34d875d0eb21d84a929075212a018433d903b10a2421c429c4b125992146428855d09f641fc27c80d91ce521466c5907f10a2269c2cc48518c96214c428917d23fa10f490387dd0996133401f900d212238fca208fb89b1712a44408ef7028a3d424d3c5fb1ea11f7633b92188d371d843ae90750cf611d4b5b40618d3601840f281d90caa1d744d380e50fb9269e245847f21451f768558479217d01860ec86550ca21d7434d8061216e11e486440618d3601840ec86550cae18ec3b087590eba3f3c8238479007e41fc86691b10a7a1f7435e96ae8d3719ec0f2869b08b519c614b92f283cb01840ec86550ca2195c31d87610eb21d740f24445a42e06e20f2c1e51c22124c85b41e5ad4a1afc35e8dbd1c2a37cc29e91f7007e45ca030c1d90d3a195432b869b0ec219ec3ae8d8b00c258a42498479265e36f43a681ff2a7637f403c92a480c3362c34e86550cae19ec3ae80611f8607fc82390110fd23efca948e7521721d3427d84ff2145) (q (ReplayFast.packedGroup 6 0x1c3bb86750eb219ac0ef8661258655943968319068619044148c79087a32243ab8c8a887b117c3bc87770b661dd42db872f0ac622842bc892f15ca31d490986df19090d0e0ef8007258631ec8f981551871077e3ac866b0cea077c22f83210b5a16dc2a89011087a34a434a887923fa216c64985610a8231ecae68343187115862db85ad0aa20c840038acf0972573463d80e502a2329221ec5b70b5a15443ac866b0cea077c22f8321000e520c21e8561159e12e450287e710ea21ec414917d240e00e40708c4a8fcf19ac3f345618a7a14fc6228a05190d10f63ac8675290616dc2d685510cd60c8421e853d0a7e311464395cd23da326c9398878887b1d6480885b70b5a1544335867503be117c1908007075e0ee456789250972011421e95cd064e073c55c865d0ac21f9e4148c868ac319ac21688750e3621ec43c88290f5245f43f38c82887b1dd4570866b08be16cc2db857b15ba158c2b285610abe326c60d91cb10f645f421e85cd09822034460914c8eb319d40ef845f0642001c2d685b71a461d642a88d4f0a7a2b3c8f984b88eb3077c00387770cc24b0cab2872d0632320233ac1df000e47cc3ac8c3f25ce077c3ac8d2323e630fc6a79297104647f47cb8d5102be19d46884759a3e61d6461c820919c233d4a928cef1a4e1be46924759914a077c8f980070eee30a43ac89cf8cc24b0c18c95650e591d660ef91f3114a30a400387590d66197467791e720524bd23acc5b70b5a15440ef91f308be12e433588a5185210b419087591a0a33fc29e89cf186a190494b8d090d6a208c3af87a90e12341a3acc5b70b5a15440ef845f23e612e419087750eb2355c620853d04122ffc67495250dbe35523acc5b70b5a15440ef91f308be12e44528c291abe2fd43ac8c4497eb0c842dc85ad0a7a1afc35e8b1d2a762fd26afd52524d61be4a928d630ebe357a614d543186e33bc1048a1119be1be4a928d16914b077c22f91f309720c8400385b90b5a0da410882072a8630e461992f519de229433092c31cf6559461484f1184a14fc2688bf4914b0da40a58c2b114a1dba640cc8102ae3442ae6c045075e16b48f580e10305281600391e7062e19745029306ab272b3c38f8ab6aab70d7c10291f891430194450553b84fe13c2a92c7790eea5116159955aa5eb511462051e7809e479a508cd150422310244ecd4b19de33f23acc20919d9077e32b889d03be148444a8697034a1ddc3bc86570c72009490d85ad000e005cae492f50eea1bb4a9287592a761b7c508553b9a4e355429e86bd13d91d66a9d875d0eb2359aa9dcd650ec635a2a92c45f0b661dd42db872f0ac615e46af86df1435357e19080071a4e35546af80330c8e3e5c417917d240e3ef46ae92c319092846003877513fe284435e8d250a7e14f464192c31aad077e0038657259e077c06e8d0103be0c843ba86e3019a4bca44ec5b3076a437444e944599de30d244ec89d28734be4502c3bb075e50e244ed445113a311461c865708be0c843bc87770b6616b42db81a50e5e15442bc853d0ac62fec502946b8d2e18e2a22c007258630a43b38157186d22563bc86cc86435114a9280071dca11d493d8321112a51ac927953b090e30bc0ae8c36aa7730ec0ad8cb0aa4b0c8444a8230934f001c2dc85ad19de269c27854c7800e16e42d684eb051213a2a35c5ad0b6e51aaa22d4450642225461f84871a61511644a8321093a121461d544181ba063aa1cc0e101ca0a42950d38d08e5432627b8c6e86430ed419080670b6601a40c8432188ea001c190489588ea2254864800725414e1e0368088a5af085c691847319fa03949c64895a5ae085c23a8007093a348c239942b286a4e346a588950c8a4e1c6a7542b842e33f29c6c0070b7216b4a1a8d8b09dd225624e821725ae348c83f86831a9a16cc21a81a50b5a1de42dc86630e2635449478ce70cca001c74d826508ea49ec2398ee5287211bc6a58c550d4a4e1c44a8d4ea70f001c973d2c302aa320244ac02f033e14e426482f50e122246390800b912222543d487c500160272864d2d7187241fc3418c4308ea085c61f86fd187a41fc3418c43000e3a6c3318217187e0eec1d7943908de432414852d78922001c10b8493187e11d4950c06d064301140444217834a195c39c40078642001c950821719f14a860d28321251e19743458217043a33f467f87790eea1be43768d00a51f1de43bb84352cf526663ba86ec800f001c4cc8321042e30d24ccc321042e08744cc8cfca4fb1de43ba92e693330c8410b81fd0ef21ddc3358489251e10cc3319213133249f494d877919fe511467d529b8dfa34024ccc321251e41fc344821710f247f44cc528f83fa520c190821719e90d6e3bb87750d120d6c3aa5279809e4a3a3f3c6b708790c86003832104561f9c61a52218c82125494d516ba2d64b623f3c32104561f9a814c15518ed26667cb8d068fcf056c65246758ebe354a190c7e7064240a44cc8674a0eb13fc63589db80de46ea4ccc15919651f9e34c81a50cae1ce411790290cea1de43bb907f0c7233e42d983b50eea0ee42db87e708fa41d41af8d070d3e279c4cc87330af2276a83ac7e708fa16b42db875d0eb21a7c2a889d30a7a359a3f3c7e71a561d7469647e799c207f495087e710663e5a814c321000e30fc1178c34913b) (ReplayFast.packedGroup 6 0x1dd4a2681df19de34946aa866701ca310401983431a4a0c84003843d1aae4b0c4148c82887b4754903434399de03946208a11041233a4345854b210d077e0d281df06864a3c32e8cfe868716cc1da8cdd0412437497a41df99ea077c3208321253a34020efc321000e21ec8be8cff0512313401c943b09921f9a025c779298e10f40c28d2f042e34f44cc81df1a1e061469782171a7a012c690864106421de43ba868308821bbc67d827f0566314c672916b1409077e0c28d2f042e34f400381df19ca01e437c8d43117e33ea0efc1851a5e077c6a28d210686085c69e87750df219d21a1c2171a7a19b40cf8641085610d419080070ef216e43bb85b30b5a069438991e70c72351c63f86830e1246ac8808d4283bf061469782171a7a10d43bc8777034a198431c86831331012e69081851a5e085c69e94c7000e012c62983431a7e13440ef8d45114a1afc55144418422081c67d8c3d1f7e33921a1c7792cb9077e69084d10e3216b42db85510a7a2b72025cd210642001c025925f039a0bd43308d4503be0c5c63f87ad0e12351c3af8d4883bf061469782171a7a001c02581cd0cc20a2469f94c70686351469085ad0b6e154429e8ad70d8e2a920c2c00703be531c2208a2912560614629804b039a33ec3ba80d518d213fc33ad15d1a850d0e6878211187a037c67d418583be531c0c28343088219d469e8895145224ac69f80070ef21dd45709307062e343c1038ce519f61be4a228d4295c313446a285ad0b6e31fc2ac854315bb1afc5924a298ac233ea495c1df088219d469e8d3f1256266637c8d42925711040ef89991256314a4ccc44103be34fc13283430cea34f4320818506421de41dd83af0eea025c01c84d1140a0a4441394450f8a33941048c3d01b23f0c63448958ef21dd467d85611a7e1be46a1944519ca08241038894914b198400381cd27fa011468782111879225661e84291a1d19d60ef94c70cae225432b84410686077c22f8321000e1de43bb81a51a7e19d431c867b0cfe351c63088a518a65324495c27f19f522963238a050eb3208c8fe928c8ceb11040ef8d3f0eb2350c1a18657298e001c3ba86751cf6314c26886df13fd19d622086748eb31de433c899888831de43ba8441283211043ac8cfd0eea506c4524759888224aca9281df298e1f9c0c286ff19d2082462080d90eb124ae0ef94c70fce1bfc67f491f8ef20eec1da87750dda1bcc34282bc914b13e4635444189ee077c1a18185298e11046a68d010cae1f9c6aa84cb0c8e0c840038e7b18b200e450288270f8a229462184f918de1fa467582051a2e493c642814d196d229600386571cf631642dc85b30b5a16dc97c826501b23f0c8d7444189ee077ca6387e70dfe35521a1c1df298e1de42208d230cae0d0c2208d2303be34843bc87750df6506469345618ef219748db444183be34840c2800709ee13e46938c65116633841048c3901b233d21a1c6cd1a4906160ef8185298e1de41a196051a490d0e0ef81851a420d0c37f8d228687195c0ef81851a421de43bb81a50df6349c33c91ef0c7106160ef94c70642001c3bc8777034a061422086570686132c60d8acc8687110432b81850686077ca638321000e06942b0876702ae343a2b0c1050ef21ddc2d685b70ab235145fa86bd183511060c28343020a077ca6380070b5a16dc22086610ab2158437f8d450a862b722b0cd3d1a9e132c2a18ad6888306143238343007a077ca63842d0642001c3bc87770eea06942b08d3d0996248c48f8adb08821ad431c88230df6199437a8d4d0f52484c3408ce71aa21cc47d24561830a1bfc0c2864703be0c8400386751cf6314c2b08a048ceb077c67d418583be531c3bc8185087b581469f4185868604140ef845f0642001c3bc8777034a55940c286610a7e2b3c495843c830b0d0c082956503be531c22f8321000e061433a8543159e12cc3f388a4830b041400383af0b5a025c266818515ae042c5144561a2fa21ec7e74343800e16b42db8343258615442b04675800e355c1448c5a8ac3001c1a1804f03be531c22f83210ac219d45708c53184a12dc56684d11a7e4ef467d4c25800e4b0c6a283210ef21ddc0d28657184a34fc2688c1b17e9309632b88949837248ca354ae1800e077c1448d3f15c233ea5fac53d159d2b860ef94c708be0c840038e7b04fe195c25b8acd0d8e2a8233ac56103be33ec33a80df18a519d62b081df298e1f9c69f84d10ce92b7635e8ad6940b00e493f47e78ef258122b0c34303be531c33a84cb099a1f9c2b048a58cae001c3bc8777034a355c45286390cf224be27b8d54914b14f449547e7800e195c3f382891cf633fa3f3c6570ef21b3462b4561899a132c19085610fce22944978c5528b23092497c0070512249668a8c4102b232d2452c007114316cc1da8d9303191f9e0ef845f09651d6627c8c6c8ac3001c96181df08be0c848f383170cba15846ab4675800e077ca63892306422b3422f87790eee0694259865728d50d0e0ef94c708be0c840038c7f0cea2b34ab2834315ae12d429e8429190d19d600384cb099a320c1448c4a8687077c22f8321000e0ebc1dc81a52aca0d0c33086572b06321c2b0c4b32b250d0e22f87790eee16cc2db83430af232242b1892f15a210f6b498638868731fc3bc877509ee458464241df8642))))) (q (q (q (ReplayFast.packedGroup 6 0x11fc7b2404b8d4e5774366402f807e4b42003c04b005e191400385390ac1001e322802f0632343c025907f0b660ed41dc85b7000e34f410b867b0cfe15e41af814b02ae32540af8c7f289e30f2003c645005e0c64687800705124b0c0ab8c7e85131914017804b20fe001c77282f50642351431f828908810c660178645000e012c77286630b5a16dc18c91e70aaa1582144c6830d0a1a046978c610512351a322c74b000e012c77286450e561c4a3a5c645000e012c772872b24f51916003804b0c8a198c8f385ad0b6e15543a54645809619143a5d27b0e27148495e46978d121dba322c04b20fe19940038ee505ea0c8429c8645095a12ac24f8697186e344468c8d0d0c7e016c1448d1b0d12337c1048875265e33ca352c85b19211a5e0258645093e12ac25683af000e3b941dc8327022a41fc19086970d021a24352815f188a30ec6218c330c7e052c10384ff1856500c61346a5809641fc34083af000e3b941dc83271a6235340a58c970e961d2483a46978096191425588a48c8b001c0258ee5075e41fc3318e9b077650dc237829101ca191433a8697238a001c0258e9b286e0eec1d7866308de0a44072815f009641fc34080071d3650dc1dd83af0cc611bc93582908d2f039433a8d15238a1a049654645800e012c1d78e9b286e0eec331846f0522039483f86650642085c33c867b0cfe1a5c61b8d0d1a2a345c68d8cdf085a1a947cb819f105e3464322870910e51a5e1dc83b50cf619fc1af815f0b6616dc2bc8c33188e30ec19a8563178519d6688815f187d158695e938d19f511066a186f91a7e50d467d41df8df2356a017c1df000e012c017907f0d021a1c2b08441286a4a6a220c92f1a6500be017844103be1a34452804a8ce30f4c89e9424885333741038cf2805f1104017804b0cc6001c2d685b708521a5a220c1df0a16012c33184330ef21ddc95e938d0882484c94d46618c0a1e922c0ccf90ac6341a220c50b00964af49c681df2536012c331907f0d02142c95e938d03be1a3400384410ce231dc96191e70edd11060258663005e160483f86810a164af49c681df000e3b9417a83210cc21102338c04b0cc600bc2c0850b257a4e340ef83210a823414330c42919f233cc66e88951a0d1106682863f19f23374683834380ca0a26384928d11261c820efc02f0096077c25780070ac2352ca1a8cfc83bf00bc0ef850b0096001c02992a119f20224033891f1255077e025843b09464b5a017c5610096001c01781df0882085ca1594351a95077e003804b005e15840ef8d33286a33e20efc1df0a16012c144938d0fce4af20efc1df005e0d0ca158cf88687077c0178cf90513012c83f86832535077e2b0804b000e50d4492402f8ac2142c025907f000e117c01792a1286a24bc33c84ba805f1de402584330eee198c017921320fe19fc94d8342805f30d402d8561009641fc0038ee506421dd467f8cdd0512313401781df19fa4a6c330807f0f761bd433886f283bf19e40ef45618ac2248c33a800700963a6c35983bb075e1c4c148899901a6247a4ccc00700963a6c35983bb075e1c4c148899901a624aa4ccc00700963a6c35983bb075e1c4c1488999134e34d24ccc00700963a6c2518998934f1c4c359800700963a6c1dd83af0522012c4d384a309fa034c63349a7800e012c74d8999816611ca491c00700963a6c35983bb075e1c4c148856120fe085c33c89230166465a495c4f921911c4e2b0850b009641fc9508713095e085c33c8923987613dc62147138096142c9c692bd000e362c9508ee508660eec2dc85ad0b6e069438984bb01b2020404a9640914b001c8e28ee4912b081c94047138096142c9c692bd000e3b9433184330ef216e42d985ad034a1c4c4524561809641fc37f85610df633f433c8d008ac301ec285804b20fe4a849c692bd0fce1bec44a84bb0d06158244ac679112922968e287e78096198c02980070b5a16dc9414697a3ce1552330c07b07760ed4b3495428ac31bfc37d8d4c868713dc6a641df89ee34020c2c6f91a69012e0c281df042e33e40ef8185042e012c28594c70ef21dd42b08d330df60d0a0efc04b030a077c69887e70dfe34ca0efc1df0cc21a5c3f38779242e35523f3c04b0a16531c3f346978dfa012a330c1df0096142ca638d4b0ac233f20efc4350096142ca6387790eee16b42db81a503be1a5c6918d4d09961a0c31c86611a9e154429e850b0b6616b465986050bf6302244ed2e5031d1a5e37f804a8ceb1bfc61f41df8df6012e0c2804b03be1acc33a8697113a47cc61f489d842e50e461d46978cea012c0c2889d1a621a5c3b48d3a8d2f06144528697030a343432b81df0ef21ddc0d28639125633e432b81851a3e001c4d38e7b12461344628492b800e06943bb87790cae18e400b90230052009490d8185040a33e467182cd08d922961908007114a50bc67c48a59a1a0ed41dc867b0cfe34e4aad8ce2913b085c33a87ad82b632ca33ac1850f5a19d468f92191a4d19d63d6804b0cea22740c28c3b01ca33e244ed1f32432310a33ac7ad030a227469a8033030a33e4a928ce32026082433a815f1a1919d60c283210cea10f469b489d8f5a48640ad8cb6912b057c68b47ad80961be40ef4675800e1ddc4e741df830a077c220cd3319de33e21a1d4191a69077e10b889d0ef2) (ReplayFast.packedGroup 6 0x27cc613903c94232844245849108f2087423a8435184e039485d4c278c56188c9664a1188f21244613815d1421309e21a86731ec928462488479086a40b48258591843a08f42c849f3886a10cc4f99099092e425a4f9c48508fe42924ead43d0ddd21ae3ab87e28b2311d431586230d4108c60148017086610e45088124843b10cc21a89f3185608c423a86310c56188c24384930d4231444ea87d9006e1d8c850909f043a16446138c550d9a30a484d45918c6218ac21a843313da56ac376909c843b1c240fe8493090e10d4219858b0b2221ac807821d1f7600c432691b105fa5452628c433086a27cc61587690fb130ae243849d0926426256ec479090a37b2508c5510bb6047a4f9c9f3142210cc21a847909222b746fb4c298d7a27e24f9ca11046218c4311843513e6157423c858b184e31544fc86cd0d7a37e24f9ca11046218c4311843508f230a46138c550d9a27cc6fc4c29886a284423c84911bee37ec2198439185215442d380370af130a6508853d0462165c5054c27ad0628542c38a0a95bb1d8c3ec49f38d7a27ca508c4331422373a4f6c5f313d928462198d9d086610d431584751bd212146f686230d4208e40ae8dda914b12446fb4231914a10cc21a8231124a1f624ffc79f27dd273e21a84392d1d217621a84390af2502470747e58eae15e210bc4110c62188c10b87e50baa175c36688ef0d7a14447b847e5a44a085e3f28217082223a42eb89cf13ce18c4315885d124a1bb4aa8485d8fca085c20888e90bae273c4f386310c5621723f2c4110c6218ac28f87e511de175c4e78add13fe217637686df196d1f9628f86310c461b3435e8f85196a249210bc7e5042e10d4658847b0ce632ca10bc85d124a10d43398216924b10dc21c85ff0c0216ea42ec7e5086a11e47b647e5924a10d4219885c88231f9421984351ea6104433984851ead1f962088479082210d433984911ec919ce23a862b0c4610d433987e51eda1a843b181fd006e1da47b48f6b1e8a1c242498d9f046a3c4c17e84448fcb11e4339c4750c56188c21a84331ec23d4c350876303fa00dc3b48f5d1ebe3d0c3848673090e36741148f2300ca0cd43f292b090bb11fc7a947e58fca217478848a5914a10d42198a10984b1254aa64c1b8c6218ac311863529a6248c4c74a11942237a423f8dea9423122c23c8df4914b124c45249d3984a55624d3c2e707b64e12495d67f28f9247e385852d8a5a52b22afc5d126e25092208cc290822157c48f892b1415247e2af81690052005c48f84350866149409084b3134e182c74581570ed23d1a2afca110822157c4e985d9002e00a4012801f13ea288431886232abe1b3435e95a895af0b4c882455f8822274c2d3855f13da28524e9c43308722b5a491c2d7037a0a3a2afc4330822247c1e985d10052007c00b80250abe14844fa922911721ed4aac81050aae1cac99c898e8abf10444e98539134e0f4c2e881630c62188c21a8c271246130436692290d7a22bc85e855f1091274e20885df142217ac51089d313db10d421c942093a7179c50a4411934e174420889ed13a6247c21988670f9e4444a2f9425012e1acc29084ec93db30a44f688670f9e4444a2f84d1284927b64d385d10821274e4d385d113a617f42ef8c2a93a730a421988671836274c4f64c2b886a10e42fe85e10bca27cca1089fe985330ac4d38925123e17442198c2913a6219c2088c509853316462989a7124a30a45054c59923e14846154c558bb256e2629c9a70ba2314c2f185fd10ce1f3c88895590a8222b2614cc2913d9314e61589a7124a314448f4c2987a617447f692290d7a16849b849259852249421985ff0c0232b489a4c5187a61744014801f002e0094290937513e930ae4d38c2988663d524d3c9a7123d309e505892313f12b861f4840a934f145c2858433086a12cc6138ae10baa269a570c6310c461b340b48029002e284409083d308662b843ea88bb245227b4085892b1d112b86a2f809728de2b844f64c278a160f4c31886230052007c00b8433004a30a436689f5184e48a435e88b9216e1ed43b4955902ae41ca614c6310c56188c31a84331246282ca3787d51176509489686b3216a534a570cc2708662b845fac4cf1eb12b862198e1e93a71f3c88894992ab1247e57089e10ba22fd44e9891f10ce178c2fe850b1246143c4e64ad795ae1542613c4cd099624ba612d15b2849306e3e791112ab2150c4564bf595c2164c4f04ae195c217544e68a1113a618c431184330d9a1af44958f5895c318c4315939713ce1bb436f8cb715bb17c489a4a11886610e42e98a1115af154c514c719020a0342508c43308725a9a4e7c7750bde44d24d3c43708664fa427586b31333025c497d4ff284924ae29e853f01a124962198f60924710dc21984390bb21544ab484eb0e321acc04b8dc0923f44443e78433115a556438c81050a82155c4e948a5886a10cc24c8487212d22561a592da8d571a9c35582c2912719fc95444458c9a00fc2228f208fcf04340848a2a8faf2ae40858a248e9701ac964405780ae126c03f471380b600c43eb4647a0f259b2322c3d10d7e170c3c0456187b251c2220c64714090c861908edb0ace3daa190c5650ac63b7a18cc3191d1214f474943198a8214fc7ae428989f2394a10bc2171ede12147b14217892e)) (q (ReplayFast.packedGroup 6 0x263c1ee874313ea0f1c9888c970306256c6308a21012e478c1f488b711761fcc3db95b326c21024125896f06e6548c06682d1260a268a383c267131e0db401480170e0e064c481932b0bba02c489247079852005c0148025003e27d434685cd078e1e0445b88890e0d099e1b682670def064c481426785ea314c31886230052007c00b8635004a099c505872d0e3e04944fc8c6f0daa27d46308ed084cf176c1bc8c9714420fa437b85df04ce0f0440f46f78bb6325c51086310c5644d41da83af031e060c06680d512de1bdc8664c978eea558247ad20f11ea1f8a635cc6b20e2378264ac71f1d2527e6014801707be27e2640c0b109d527e605795bb024a05f21b6cc530c6218ac31186350822240c1b683c7079a0f444e1898f29a64e8405782d90d9a30a474794a51dc10db620889030c6218ac3118029003e005c012836d274227d43668c2924523e14457879f144227e4169896f0dde1b847bf4c758a224e524fcd10f0822240c1ec8a2126924e9c4d1436d9386104448186310c4610dc2198c7506da176c1bc840f102e444491489f9016213c4add86ce86db0bd420889030c62188c31a8a0b0e5a1c7c1b686310c4610dc21985dd016213c498886ce98eb104448184370866263c63a922913f2177405884f1294e1acca6b8a0a98eb22ec3db89c321e2268c457910f070a18c43158747241e23d4a5547d18d6613c21c2d5b714410db63668c291f010b3eb0c87cc84cf56ac3c641d1832653120e7c16918a618ac014801f002e31d4133896f03a2073c1c88387023e24cc0fb8ea11345073e133896f18ea263c0b48c530c6218ac3118029002e1bc437182db05b224cc0e7895b035e047c74f41d198ea05a40e882cf0c46005c4ad8c530c6200a436786bf023e3ab2167c3d7245e074616c826718ea18c43158623003e005c219895b03a20b3c04b809913f20b6c49981f70d9e1afc27680e51c910b3e133896f049a174463a898f0796314c3e8817484cf099c510879f059d099e13382cf85a631d44c7816918a6188c01480172652109c4ad81d10722047cb18893284cf188c00b8c7504ce073c499898f0c620b3c1c38e6112b61b3c0d786bf05a63ea2167c2671266268c63a898f06da0b840b48c530052005c21985d126d64cdc5058719023e155a133cc75131e0f2c0b18c530c62188c00b82cf070a268c17083ed07223984367895b03a2174489686bf115e22e440587b502ea099c7d44385859e0fcc3118017070a079c20f8e61075607441af875d048131d663a893302d232042084c7f819a25ba63ac3f507aa0e3462c93bf083e1e7c4b782d914420fbc9dd895a98a731d4629890298eb31fc64a8c75020a282c086898f07ba39644fc807b0c62188c00b948702fa169c04b80df015e034c4ad81cd0daa31841e88c970e324e6c45b87f3273a4b744b74c979266007c194832b07060ec41db89a3254e25bc0ea94ba992b31fc0438c85843a2782640c9030326270c16d952698eb041463a4c7f820a10d4219821d13c212d42908c53120631d450581550c62188c21986cd185214fc6f74c75886610e4aae4c53820a10cc62981090aae1cac4c74c6f8bba4f2a636c2e707fa51a2635d675091212548364c69878e4dfa633c3cd22724e2a0b8d13b02e1319641b93e698c31b1c4ad4c5598c24fbc62a890298c306540c993ef138531661fa93b698ab06644724c538216282a477c8e911de2782628cdad04023cb2563c41112112846a9f8ac693cf0ff4a6749cf8a2e17f24cac7a50ed923d606686f08ef7085c4e1877b0b1a26f23bdc2170b4e270c47a89b10d7a18c431186cd086a10cc21c89ed0af2273c3d289c90e5e265485b85e507da1e2c46091110ef6509429e88e50bb626da4c0c0cd241d24963ae94aa91eb085c4e185dd11ca23be0ca8410911b08d40e742179422085a41dc2cb22e1108e41d888c842f18c431188ef0d9a085c31586ed043a108c30089810dbe43ac35e85251399108e2f886310c4623bc36682170c561bb4211821d086e10e430385bb124a23d44c0c52513cd23d600383bb0a161a3410e862b0c4610d421986df1a6a349c6aa8cd312961af414691c910a6208c8ab8c4323fa3e5a477c2170c6218ac3768423043a188c21b84330872175428f86a113ce07f436f85f10c0e16ec3b18769000e349c6ae8d1725ee334a10bd243042d217686990c509f239e210bd225042e182c21186310c46169c2e985d50d9a1e8c3ae876311de21740c989b090bb1af42888435086642f47cd885c91df10cc47788f50d7a14447cd4965882223a2211c423086a10cc4b285250965259610e89ab078e4c7c4b28a1113ce1b844c092250baa2734613c5110d7a4e4a508c6310c561e74b6587e29303142c29191db1399108e4c086230c6a1e8c2f883f50c0e108c2e983d50e5a1dca4a5c6bd0d7e252a492c3af1249260691996ad0a4a148c4c080d728f5260610e8391071a247498088e90c62188c01480171302047c0e781092c62251c366828e93e70fd496a4673a09a3e8c1358e348b230fcc906421d98a211fc508859113e610cc23a821d184e40fa2c8cc51090a284410e843301ca1644820815d0ce5164610e80e518a2121450884330b220394219902a8b2316448204c519422314410e84350866039481e4c518866284421a8475043a) (q (ReplayFast.packedGroup 6 0x15ae06683ff0873095c16682c288670f0421944378ad635a2219c379081508761ff9318802f087400b42178bea30a200bc01718d1007e2f78794802f007c10b8017103e17e449984330f4a3e2a10bc81f003e085c2fa84370b1a286a21bc81f0bf2005c49984358f4a554210bc01f1852207c0bc886510de443c3db91bf2b6e25d20bcc5e30b86273a00fc017042e05e431a801f03321dea00fc01f2622005c00f84370c62188c21a84390daa06644d889430d8e16342c989bd136e17d4adc91350af21d5c6ad44378a4210da31ac017033226aa315c3c515c110ce00b86df139100a627b8f74803f005c0cc819511c9005e00f821d0c6a005c16c83d7042e18ac1fa841f18aa10d421988ef0ed212cc06d84b8803f005c16c83d70052007c4f99271269204e231ac21702f2145c31588a9042e05e42f183f5002e0b641eb841f0b8617f41c88865128e443c99d86348c5718c431193a10c5522a640f8ac68c571b341fa801705b20f5c20f8623015e27e495a828f1246479a289c5e5290111b61f78e7488233cac7c4829f1ca508be057828a802f005c10b8179045e0fd420888d10c8a22bc887858d11f617d440f8c1b11ad104610b8179032a08be2088017045e207c484422f842e05e400b88d1045e142c2f28e72804b0f3c7c84017a742252c315821702f2207c31886230d9e144c117850b0052007c00b802501ca0b6c16980e3039a23a423692b51c920e34092462b842e08bc293862b0a260f641178029002e035c95a8125071a48ba315c3d92692252c10b8179103e144c117850b126618ac31184350052007c00b8433115212e40708087256a0734952812505820e3449b88e89153207c31886230d9e142c499862b003e005c34f84b129be4a9416088e91c921da48324513845e176c8ba80e101c64e8421984390a261544a088767115127366e58201041e407a4b2cc511e3924de7d88c7f03fe3712488cf8b1eda13fc72a490d8d7e5212474c90d126e244435f85e529091b461ea8c588a2708bc10b8526845f207c11786d111d2144c4b284350866037c25a4965842e05e49d08933032a145c48486df20ad251e1fa89330c560334161927105820eb4969841e91af0654484933b11ad23a610b81790a2e08bc2898933086a3d8c7b984ff1c9e035479a46d1845e087436893a112c91b4610e822f042e05e49d0819511d1144e21989ed09d908be10b8179190a144c642862b0c461b443508391128e507c368822f0446415248ec3d9245d08be4a3941f0da208bc11d9054845f08bc16d823e845f251ca0f86d1045e4152368c6310c461b444a38c85219e415421a90bd0866429c23d86230052007c00b802505a60b6c23681cd202a24724a3cc85043a251c36089cc990b10cc21a84b30c62188c3688c85129632b43b496a9210532b631886230da2252c86c4c979c0a080480c4c85842e145c0bc4c81800e332429e8cd493470eec4d14c7f9fde080c818400381b2000a634c21702f13186066954a8a27143c28989cc98a70fb48e949f59be627d46fe4c29819a4b7260dc0cd031d288606692a6942b1f3cb424925899a132c7114437886e10cc4924a0b86d220aa4fac47b1c1527b631886230d9d278616c83d72659270e7aa8e211ee1268e003828c931f42ac85f847b21a10e561ca922892df0f3c9fd495b8d824c5a499c6310c56207c376459185961642492c5dd1901240e1ec841e903f27b420185f70c6218ac014801f13021bc4a55874729c11c1eb0788168def24943f146358822235a301c4891bd50e1638a860286db06bc0014267a00e219a118c4030589073e1fe85f7031a518c1a9842682f305e44e181cf12060f64315801f06da08c49a282d3134646440bc89c305a625bc0e7890307b218c431586230de21b8c3a182db0d9a30a449981d5204108c61338385131e05e44e181cf12060f6462986310c4610cc11885570302282c2ee871f0d9a30a4768438582f2270c1b68267039e240c1ec86230c6a1d8c396821d0bb627840c180df28210db6133898f02f2270c0e7890307b210cc21c934913460b841b7836d2be2282c2ed855086db05e44e181cf1206030c0bc89c3039e240c1ec8765245d099e0bc89c3039e240c1ec838d245e099c0bc89c3039e240c1c683d90c6218ac3118435003e005c2198743277e0b6416d86cd185207dc49981cd1c92022407296ab0ec612ca133c1791386099c3cf8a21039e240c9958a0b071a0f64318862b0c4610cc3a193bf0d9a30a44b786ef0dc2439c29e90b284cf05e44e181cf12060f6462c417986da1bdc133898f2656282c0bc837313464f942c48a1482f3099c4c7932b141617240bc881f18d2169c1f183e718fe063a0bcc70712b632141b681931206099c4c783dd0e864cac50585c9078e05e4614878082f30db40c9890304ce263c1ee8743103e05e41e386310c4622ec1c287b70d9a0994133898f06da064c48183dd18364514a91920112dd256e00b8029004a007c1b681931206099c4c783dd0e8627d49958a0b0e0e18c4311843312b61b5463091e30b2a27841c2853d20850e16457910f192e03749078384992f10d421984b282f3005c0148025003e27d462986310c4610d42198179015e1b546308ecb1d863ab475e847b01be038c25b89e0903f005c0148025003e0db40c9890304ce) (ReplayFast.packedGroup 6 0x2086333800700b24ac437a887928fe1eb43b28cd48f5b190c0f147398e5219bc03182270a76198461e86fd18851ca63378063044e14ec33085b3076a063c06c90948cdf089c2d983b519fa19bc61f867b81b2063a337c2270f59133e03182270cde133c67e466f80c6133c3374677ac26205a337c49719f519862678cfd19f6125c2678cfb19fa001c662864319ba080c33686d90b660ed43b2875f0d2a3414683887b10f2469c37a944b24d231dc64780f90cc201a43f0889d19f1198643f87bf10f21bd443d91a719fa001c662864319ba080c60e8c350062392c02b8863037209342c1c3d125d514fe00386430c7e335229dd27d044e14ec84a8cfc8a77018c267c5b30b5a1dd420e8660890333f421bccfb090233e21a8c5ad0b6e3e5211ec00707760ebc14592ab1345089e3b4806283cb1b8c36f8b7883bf1b8c9794063800e336426781df1a760d446a980631126322c11e8d2d0c9e11e47de882323fa089c67881e50fb9089e26781df1a760d446a980631126322c0038cd9047a34b432784791f7a208c8fe853b189214fc2db85ad0aa620941138fd1193e10dc5fd453b86d23e5c34d8d68847b005c0ef8d3b06a2354c03181fd099e19543b08d691126322c0038cd90ef21ddc2d985b70af2158c11e89d70c7219fc67882011892011c847813f193d08f61a88d530caa018c44981df1a76133c2d685b7090e31240238fcd257d018e1a88d5303be34ec26785b30b6e018c3b081e50af214ec2438479189234b411e8047211d14ee64f8d69076a0ee42438821189233c41b3823d06762b0a031c3511aa6077c69d84cf00c607963b085631ad1018e1a88d5303be34ec267853b03ca358c3378063106a4b8c1138cf100ca078468482390eea1b9c56a42278b6616dc412857a80c71f742318cf100c6209464f41e5802e14ec1a88d5303be34ec267800719b21de43bb85b30b6e19e411389190ece18e46b3863b0caa34b47e48c8b0cee20bc3ee8cf1104a1d2c0f285828cef00fc8be91a7005e1c7c0dc42278cf21de43ba822719e219dc03287dd106a4b8c4ea453b86a2354c2678ad1047234221a8c1df1a7616cc3ba85b7090a0d446b1853b1ad215e42b186df180514ee267800719b214ec101820f19e23f44624453b86a2358c0ef8d3b099e1214335800719b2190c3ad86951ace21ec43c91a723fa512c42d84ff1916327c63880f906a601bc3f0813919e215747e8941518910d460ef8d3b090a19ac267800719b21ddc3ba867b19e21a1429d83511fa21d6c3aa8c491ace1574107941524ee21d229dc0170eee1de40ef8d3b0cf633c49098685034e121434684cf06d216cc2db8d690af2158c3b587290e321c8c32f8b9b17f634b429d853f266e322c170889317860e24568467b890a001c66c86430406019433d8d69281a49dc946467b80ca001c66c8203090a19ac32192d903c621e419791fd0cf5150e51094b883bf001c66c81df0a86354c10189428a87077c4498c8b128e35a4267800719b20ebc2d683b90b6e19f43b38d6706560c0c47d8d2d0ab2150c4c287390ca2356c0ddc7090c9a3c8444d87af0d7e06ea47dc0171916001c66c8d6706060ee41d7832b0ef21ddc2d685b70caa18e42aa85411309077e4a38d690b660ed41dc85b703be34b447d8c9f0afa159c4538cf106ce0cec5e184910926354c27d8c4891f7077c4a38d6911f6473c6a948fb800e3364696864f007e133c3bb8669092210f441491ed1ace322c43d831b01f245f472d802f009214e4b1088fa83bf251c0ef867d12ea327c09f89090ed5077e4a38d69000e33642d985b71296354c32181df281a21e437a8975193e15f493488a719e125d64ba8c4902b632fa4bac4cf008e423c11b8d0883bf252c6a9849d092e31246a4806d03bd252e3bc87770caa486c8cd49478b660ed4b1e4943a32a33c2499c0f925be5052484c80f1915133e68e84cf02be3122267c4cf1a11208600b81a70ef21ddc24284791aa634b433f86550c7119ee34087770eea1d542ae8463090a00dc6a941df8f92502c0ef8d62899f0394267465390f64b62267cd1d000e242426795411aa61dc46a4865319e23efc37e8d628ca7001c66c86430cda1a5443d8879234e1bd474e88211916327c07c806911021f8469d44cf802e242468e800719b21de43bb83af0b5a0ee42db823b099e33c40ff8919126635a433d86390ca6596c32a8d670aa2564a499c3b507721cbc1af91f8899f037ca0e84ce92133524484848b1a5924266a48909047616e42d6919708fe34ec8c180df09dd242624b8d52912707f40038cd912123474aa0820b03fe31246788d09283a037c44980e5099e34b42458d489213005c0fe800719b21de43bb85b30b5a16dc68489091892083c1008d5319e2069c412867f193e18e43b386551ace34b42a888e90a7a124c6b4857d0ace2fea484d2c900da03940338d3b1a9213e463848fb9a5a356c0038cd9077616e41d785ad18ba0a4c278826b1b6d133e6ad8d49000e33641dd85b9075e16b42778c5d0526133c1358b1a91df0edc1d6832291d319ec0f286a084df06bc13748e5802e028cb2248d7802e02a489048d1802e3bdc3f3c02b013e047a3ebc7e70fad207eb29881e9153005c32e9412903f2fac2c48bee8ef7164c598463584ae0872318c8b9108a43da311d10f2675)))) (q (q (ReplayFast.packedGroup 6 0x324c61c8d93044233d2017c02f1a1a0afc1078cf3186e3efc68b86fd01ca343a15fc66b0c86520c92a8829186e21ec43c8c79057e47f4352402f8c86083497b833306a2520c69b835d007e190c3bb917d234e00bc8e491f7037214e417a872d0cb21b0469943518c861ddc61d8c451fca495417a887b22fa469c01791c923ee14e439686590d8e3102199c20d25ee190c1998d3706a20d7643d940d0eae34e21a8cfdf06a231f2199c20d1fbe4bdc3218fe524aa0bd443d917d005e14e41a8833301be31da1a8c5b3076a0afc0c643338eee321c625872d140a196464142bf81f2010c72d428d800e331c2d983b5198a32840c7815901b230c211ed195044d08b611381bb045a06ec113849d090a125c8ca8c3b1a5e502c69981852a4a33e2116d195227d089e0cf8227045a05740af8c2e845b32a461b422783761a340cf8063000e0ebc1dc82270852090414682bf045a0ccc3ab83250a862ada116c3b507720a341ae80070d1a090421485b30b6e08b43ab823d262a15ea11ec00707720ebc1928047047a0ed41ae868d048210a43bc87770eea0d943aa861d08b21b3c21b84e30a7e150c54e422d8d1a1dbc2db85b30afa011c11e868d000e1de41d783b9101e566c19183510f8e08b4274853f09c61202274c775153e2aac5538a9d0e660ce215fc19f00c606ec113828d000e1a341208429057e1d5c8b983338eea2b541da83b906ba2b042d985b70afa327456842bf833e0ed41dc80630376089c146835d000e1a341208429075e16b42db83250aa20afc56095931a3233b41998c9a857f067c0dd868d227e01b415f428d800e1a341208429075e16b41dc85b71b260c8c2748553051a0bfc55b8ab9227e2204330428d800e0eec1d787770772364c19185b70b5a13a42a9872d0cb20a3430e80690b660ed43ba841f0f4a1814070919b0a7e44fc55044e99b260ebc2d983b50b5a1dd40238351083e4d9c3d242bf9fa61dba0ddc19f00c60afc2c181bb04761d8c27488a105fd147669b82fd1a1913a615f858300c606ec11d87630b5a16dc2748655008e4afc450855489d30ee415f80630b0606ec11d875d076a067c3b1865306be001c1d783250ef216cc2d687750b6e15443308b9915722eb45c183ed09d21acc32891830d9e15e428e8ba9171e1ccc1b88d1a8a3b1e8c5d5851d0bca4d2c1658b3e89d316dc2d68551000e0ee41d783250b7213a4337466187720ed41af8007075e0c9464086750a7a346467686611ac919d61dc83b506be342c67086611a5513a635e8ba101ca13a2337c5b70b5a154400383b9075e0c9468a8d251aae3344674853d03fe2ae2329c00707720ebc192823b077616e42d983b50b5a16dc33f80df2a525074350829306c219546c9855109e20bfc8cf833f1a4a315c329853d1aad194e57f8a5d01322e8219fc6bf0d7a2bf20ddc2bf00c6160c0cf8007075e0ee43298c3718620cfc4748763188e0c9462282fd0cde19fca0e86a1188219540dd8c388cdf311c0038c31186e0ed41dc8c3306be19860ff9404867f088c19f876318890cfe6198007186230dc3bc8777075e0ed41dc871905fa0c9419f875d188d0cfe00b872f066a0d7c4bb833e8ca7067c0af8ca88b07067c679815d19491606021806901f204e493281248a87001c6798cc505fa341217fc0070a86331c66a82ff18e5150e90582fd060631e229fc007198a31341358cfe899f19fc1149528867f1a6439d4339800e335c17d8c88857f33f40cf82270ce90a6e07a87372525089e2d983b50cf5067e0cf829b044e0ce467e429b833e089c03183bb076a133c15f8cdd053630d4112806b067e0d3c2a1433f844a01ac06d918085371d7c19f829b041e341c24e940d10f247f47cb919519f10afe19f819d0536001c3ba81d30cda080c15f8c3504861d943af8d051a0e1c2424e891b15aa1a5443d887910e61bd42c08e4b0dca340215fc33f040619b414d853f0d2a21e415f8581a3fa1de490c8cf9243a1f743408580857f14fc0e983bb076a1dd468082bf03bd14fe242849119f233d490c940b1a021be467f453b80b23852267c339033d0cfe0038cc5067316cc1da9440833f018c337819f05371d9429f419f8e72018c29d82270cc2133c33788210f5a208c1b48007033e4b6443d8879234e1bd472583eb0ebe335c61180310372218c1709613100a052419f419f8cde018c29d82270cc2133c39c88211046194c19c829b0cde018c29d82270cc2208c336819f234e160c439433980c614ec1138661099e19bc39c88210f5a208c19c866d0e520da4003877512362794121841d0d2a26a443c83c708121bd440a86231c950a6e031853b044e1984267866f0e7220843d68823066e0ce433683690eea1c24398869515aa21e43b283910dea30846ae8bdf1c960a6c1e392050811160e031853b044e1984267866f0e7220843d68823066e0ce43948369000e1dd42c18ad5048610745ef83c70812205440b9111106a2c8c1648b6704aa1b6c60f880a906b094435c96071015160e33680070d2a21e443f86f50f7e392c37282551a86334c60f80310372218c02b85829047339437e8cea9043001c104820f19811eb639c866f099e018c113853b0cc2001c3d68cd319d6190c02c81e28f5b1ce433784cf00c6001c411805910421eb43af8cd6904719bc29d86fd19c9) (ReplayFast.packedGroup 6 0x4d741e39243137224ea563c5d7272e0de41e0935d158e2574adb931f11922b5449c4ac7a48626e62858523273227ec8ed931f0dc625c22c0cac30bae18cc31281a512f24d7449f86cf0d7e4e5c4e295f30dbe43ac7f181af02ba05140ad8151122e42347838e0d1d9e0e244dc858095870054013811f15c22b0c4708379263e0e144698afb07ce319c50285d3158d2b0e1c28ac315f50e163ce83849587064c98f8961021218cc31686250f0a1b8456386ef0baa2b0a57dc9c503262412570c97903262362563c3cd158e23841bc83e926be4c7c46488d315ab1edc9004ac78c66189439c8109244a57cc29186df15871b344d686bd1d9d27b60868c9493731e744e283690ebe1d941c489932bb60b844dc95f1136619844f6933093af25e487f89908f2f18cc3168796870b007401385f107091e5e3cb89d70f292ae631986250d9e069446c8a9d119e06bc7f34aab8baa4d3a553cf011b2e3c9c1008f1685731f3c88882b9220d2a7e319862501720f7c366965e953b1afc4674a5d8a2a4e62510c5d3272d286e1f283e712bd28164788739141927e63ce823093db18b400e91b493d3069c0d583fb026e1d341b349d788021bc24ead38b0f7210ca4e7c10b021a23624e4c9c9139e3b042478eb8939f11f42418eba939335ec6bc84771af926f6463935e936f0f2c0c995e68af715e42bd872f02564dba4d8c815240126ae2f995fc92f70dbc1b9897892eb0fd41de4951802a009c0d581a5064a0c8c39581208003190c96c81e310f6000472f494b9276042446749479e72250e1358f0e923718cc31286ce9213260c38f89e891f70b84afc48e98a224d42454c2c3068a0af2450cadd1bd1227612089371215224e10d9528911b4c94396487d8be21822439c4610a0d21561ff80cd031120a636387c0900b0f642eb92fd100a0602411c18f2a920d6a410c533026215f2402ce390dd251ea3f3d6090f051f061e3937908191d4612b87508f5b095c21c82cd0ea30af48a288a905151d062f787a107ee1e5a0b8c3c502e218aa39ec7cf2222217a39dc1050f9e55622a8c555282e154239cc3e90e6f064c1e085d12bcd0a1e3e791112ab244cc3bf427b84f60a1c1de47318bde1bca394c51123b51c8e4968951035e261a388c03925a11c3e019848f00b21f02374c08d0092005a372c18f0db70ea40c146a587aa4efa34bc74728d919d6039919c8a8f1c442a3872c8cdf13b478a813c8cc317b422146098baa148c30446538d0a0acc44a81f48c771aa404784c6802f005c88b4561802e1582210c017084118e600b96468c23005cb314583802e592a2b2c0172961150e00b95008a3b005ca6644e9802e5392240c0170e45118e00b958a886f005c3744429802e5712067c017019d0ee600b8e4686cb005ca46435d802e1d421adc01728e10d4600b873c868b005ca094339802e1d02199c01727d50bfe00b918a857f005c9c1423d802e1842116c0172445089e00b921283d7005c31c402b802e00aa0ddd19b0c4e131a0cfc05925e214ea0c2c383238503de0278f0880c70114446405f808e115a017c01700be07f40178227034e06ec346819f0ef21ddc07b876f0d125a7431c81850cb607ac0318d170df234520f5c77522b903de00b81a70ef21ddc32f928f242603dc0c2c0071a1a083466640f7800e018c6638d17041e33cc61b80d909fe318a031c007041a08446698cc51862036427f8c5e80bf089c8ca8017005e08b411381a703761a340cf80070ef216e43bb85b30b5a16dc03180f70cd6061411e81eb0d1218e4387863b05fe4954028887923fa216c2318c8d00be07ec07c80cf18bd07ae00b85b70b72001c2d985ad01ee06140d387790eee1dd42bc8ad118061dbc32f92130c72334c0f5945c847b089c03185b70b72001c2d985ad01ee06140cf81bb005e08b434683af077208f4397857917365a243b7423d802e089c03185b70b72001c2d985ad01ee06140dd866b085a067c017822d034e074c3bc8777075e1dd41dc8cd70d1218e4387863b0cb60c9492a8cd112f62adc5cf8b9b10f217ac2bd874d025607ec5bf8fa707da2bec1a286b905ca1ea20c2c0070aba158c2b28cd706b63232031c017033e06ec113802f045a069c00387790eee0ebc2d98775077216dc32180630cbe203c31c83230cca1a2434a857910f6469c0c28ab7173e2e6c0dc81ed00762dfc3998c88830b005c0dd8643033e089c11687770ef2069c01780630cbe18e4332869510fa215443c91fd10f6469c00383b9075e203c191872d0a7216dc2d986890af21c643ba8185047a4a342b1800115a2300c2cc886303d6170cb438b63051b188c457423d9a1a0bec63e41858672346a031c0170376067c113802f034e1a343bc877700c6196c34b863880c7067c0dd8643044e08b434680631a2a34cc6ab866b24aa0bf443d8879234e47f43b781b910b6000464c84630aba0d6a031c017000e0ee41d7819f064a06ec3218227005e08b40d385b3076a018c28e82ff0cd64954028887b10f2469c8fe81b710b606146278c9100ea48e20c2c017034e0bf462d8c9b00ea03e43f34063800e0ee41d7819f064a06ec3218227045a1afc0da8afb234e268c43d952524aa0612017c22d044e06ec0cf8063047a0a34321802f1a16347c106866b24aa21ec43c91a723fa3a7442d815f18f6)) (q (ReplayFast.packedGroup 6 0x1f4c1c783630b06226c1ed84050b02225c0b08a16912f0fa444b41618be2269449a812d1196058403e858913c6109c50648cb83560694082810b06561cac506489b880a1604013801d06c604e42f884050b02160c561931f031a5a2c1d4889712ba51cc4fd4897878a06ac0d285d1180652740b847d3804e0074202858106c604e44a883a90fa520d6601934d02e11f4e2f8818c86c7069c1c18ad506c5160e1e384050fa6160c98f838511a62bec3708ac30e5223aa2c1c4050fa616041e38583081e205c8889229158623aa3e9c8ff0b86101418c87d311b20de43edd1df081d1f4e47f85c3080a0c641e381a9034a160c2078817222248a4b0b88eb0d665b1c54e4583834e06ac1b4837d06e6254446688dd0752575c4f3872f0e9a24149e688f684d316043d2416791b2065c4c5416582ca10640b3858106323d040b3854f083205942c0831904d23cf22a7c7630eca5792134c1650832160418c8027002a047c742897b0a72252c0d28f0f194632945d081fd0c9a0c0ca2588d90fb6225c390891b0e1a0f8479c8947229209a4a2f83e30fa5076e7878f3d1e7e3a1432687090a820c0ca8a944a836b3a940a88f2e82cf059420c86330c4a069c1c789512bca0ea436781671e5e3d0479c875d2386076a0b3c165071e579431986250d9e0bd40fe8015004e06940b387630eba0ca4090853902ba40dc8198fa120721934384872111361ebc35f81b483b71afc46741b3928e090c7114165802a00740118165071e57942c1876302cf3d040ae903a82cb059420c858102ce262c1bc95ff083216044c5837912ae2e844cf82e1175a25ac0ed95a5194619da0b3c1650366059a121c9431c35076e1f283e7175a257a0d9c3790c6618940d381a50d9e06cc12180872952165c4a241b39e5e066e3b48f4082cf059449d891b295105962a784190b022e840b28199131505960b286330c4a1b3c0cc837910a640ca0b2c1a7033606941b483890332255c465899f07ca0b845d6896b0812093440a8817101644440b281671a06336c66188350e3a1c6c0d981da93ab27541ce95f08ffb0b84af84639834e06ac1fe95d68a9f189431b872d0ffa57943b1869f0a9e306c7a0454f8c6618b431286370a9e31bc31c4c1b8c66189436791410bb6306c3a180b11c7e13c41d480db24ad306e20c85810332306a3fec4190b020da41c487650eb62e843fe80b1183606647a04c1bac86534483247fd8c4a18dc3968719257604147a081991316267c1708309175a518c3fe896b0c462872601d57108152fee1e2924d2ac52eb60d381a907fe28125d0c3c1078624ea570c5e50f192ae612686e10b4527b63ba84032291273e74c8e1904d63ab24bdc9cf15c22612428c97b10a1233e49f8373127921464bb8379132514fe1e88fec884b069c0d28fad10a240ea20cc3f508320ebc21289ed070e0e441b488cf024a10643ba86330c4a1da436789d7122624d44858931122a0f34aed853f0bca1afc49680972c66085c48749ed88320ebc20f49d7834e069467e8cc504063372484c6bf0d7a2522467c419075e22761c6841e884f149436b441992121afc0d481ab08320f541de4419884e06a40d583bd08320f6400a80270722049408f894b13da3a5a213c909083e0efc1ea83d9157224ec44e8427119e069c0d581a50f461e7c3ae895712ba0d7c49e83ed13ae17942e882b91182219c5c1c78d158f1bec2fe489d834e069444e4ab98d7e2422093c015004e049c4ba4a05819a0af24f6c9ed140a23624f6c9d7004e005408f81a51742065455c88cc93af2eb44674909a2920f541ec890913ae10644f68ac71706233c0928bad832a255a5c1c015004e0694092811f17062e8649888ff035e042474c4b83832a23340d78afd834a3eb2563c3d907aa23640928a05832a262a4f6c9090722275e0ae86330c4a1b3c81949b99f4237341008fee921318cc31286cf1e71214e35f89568fc306a40d583d707790c6618c8199032a238218cc8ff032626fa092c5810632189431b89090e5a005401381250daa4afc36a87a30c5a189400a801d0c16214c1c886a101121dac4468881034e007401381a502a2056c6b88d7b1afe35cc6bc864f15ba080c3f048538c5a1894213877310a625d60a8815b02ba35da484c58111e317c4992488d82a2056c0a28d6c8dab14949194319804e00542c0897507b2047c4dc87a30c66189431b85f1111a4c9430385d5245a1b5418c898511e2042448449758b0206a40d589d70b5a25d24ebc5810f4651d24dcc58107ae18cc31281a9034a0b644d9d65f28860a2a2c0c015004e16044dc89791366174c9cb89c52be61b7c4eb935d023e23840848ac693af18cc312893f0d9e1afc7bf49b392f2189400a80270c6e1cb409289ed136524267478e930e3e2424363894c937326e42c08625002a009c31b811f13ae1cb450288d9130a558c3e78385102e1eac4c84a05940a0434570c10911e12816749871f070a28124ebc5d3272e009c00a811f078e160456389d7021224141bc914693af0f1c4eb4ac78ba64e5caf985811d2e3a445708ac71d192b862c081a51d06174c0d387690ec61d7474391151d2625ec56a82fd06c625da56ac1a7003a009c0d5958102712b1e31986250dfa1be47458e8f0a461b32561c5d50a4648922c0cac30b0226e62eb9397158e) (q (ReplayFast.packedGroup 6 0x3c6c1108f6b046a3dec3358aab0c863cfc74a8add15fa20cc43f869504063cac7df8f890dfa1be47ba940b1c1d2bf611a8f7b0cd6011c79f885b1dbe423c25680d905123dd256ec1fd046e39947a7422194523c6c5558f3f046a3dec74a8add03fa088411b8f2b1cce3d3a56ec04709464e1a56ad1951e552aae11a8f7b090a125c7b58f75281620c42538e0e953b03947ba4a299e7e516c7078235142f3dec5008a078dfe3dd2500c0e51e7d21b68ca8f6a846b3cfc11a8e530caa281c6d59453095e21b45004a0d9ca6514c7b58655095e21b44f44a0782aa3a52500cf8913f713fc7b544ab8caa12ac96789e989fe3e224d9cf6b093713e47ba423589363c6c74a8235133705546d54235846a514c7b584af0caa266c9678f888937126c79589a38fd23cfa24dcf3f13463dac25092e523463e247ba86fb1c1e460c11c849b1e9d268e79f82b701ba3dd215bcf3f01b236ac100848301aa14ec27b8e270f7a3e248d382b7053a06dc707449b9e7e03640af8daa833f02f465c899f1b56126c37e819e933f036479f499b89ee13fc7ba80db1ca5261e7df84a78df23e2214ac68d052a03942594295894e3dd414a8f2b04063c6ca2d89858dfe383a14acfbf0d163e2414a84fd1ca50a6e14d81531c4e1ba474a49838eda00dc3b946db831606242d386da92fb004c007813892f7011487049798cf250ba4bbc3d12c6a1e024afcee509d91eb61fc83ab05da0bbc15f87ac92af0fbc9dd427b800e09ea07bc00701ed25362438adc92971234612494986de576a31cc7470c7120862fa8820928b064cab14943870631b23a5c2250e950ee61d983b88d2f001c831463b8f3a1a5a26ec4dd0c75018e32b806292770ebc4d14831894e20c2496c00719a1249e0038cd292370fac89149198792582242fc3d310bd2456aa4913685bf0e7416f49058bd64422408c5e9102123fe7d996728c230f7430848f787d64f0a40cc3c1103123d61e093f291d70f44a7c436587060d9246ec5f72c7d1cee328952a87ef001c6d943b987760ee2162c3f70f3e0b122c1d285047a483a28fc3db024911161eb88d8867753cc40b422f87be08ba19bc6e31f150cd60d283dd0e76160a191c7a5024a0cd405d88e106461da41c78585122d0cd609282f5034a3c640d38f290c4a00542eb818126560cd41b487690ebe1d941c783830b0a3e247c38935124e245419b833b0e12111491585951eb624b448c845d0a3e45ea19ac2f5034a3c640d38f2903563d3419281ff0ec61d5c7bc8f89066a000423a8491101e3d6a46cc6330c4a06a40d289b291970e3c092464f8c9e1c3a44dc8e112f200540139602912f069c57e90010406417a3f0c31923f51e5e3f084188e0f0754813462b8c6618b447a458b8f9e219ca3c458187d20f9c4b842b58c6618b415a8415075206a40d282d7059a160414980af01be162c20187a48c131b8428d96668b17069c0d283fb080602ec4b08917132627140ea86e11f3a3724105820f20161da480e4585834e06947948f1904063de22c0c2cd05ae18cc31682b5082a100c3598313062a16044b089c52d8a4cea2c0c40307f61acc1f181a70b0216144b889a50dc607547948197017628722c2d6c52b6d1606359893526ee02ec498436381761e9218ac58311c10c4e319862501721b3215cc1a7034a05c655387691421059e1e38583034a0ae20b0c1610176160c0b3898b02e216344f4898682e310144bb885107ca17141e28c032b4a19c4b408719102e1acc04b87cf21ea04140b889830bb256b4223873d12fa162c4c34171878a1c1cad241618b0605840cb8171130a25ec87a85850f9e261c40b90f113d225da0b8c1972b8217144db83e5133616344f48a0082c302ec2c184051316281c18c95c08177160c05d8171080a16044a883a907b6064c18984050b0206943ce836302c20f944f489a4862710142c085ed034a0b141b186090c5505c644d872f0176160c0c984050b020e0c1b48015004e05c409083130e320c543b280d1112e1e5c465489b8b06064c46c80bb1136160a3cbc5ed0f2d226e202858107060da41e28015004e05c409083130e320c543b28c031ad20f8c8a44313880a16040d581a506560ea444d84050b020e0c1894171880a16042e883c50ba61cac88a873d020a205c0b889f92b4a269246cc0bb0b0610142c083830e8a1d6c46983128c5727ec495895c862717441b481a9034a0c4c4d288cf07ca25743e0968107b61acca84431386d20fa444b862b17f60f6c1898817293e4444896894c91a7064c2c148cfac6a44b239dc5d1078a103439d957482c306941b1816091371e74162483587b60c8a3e9c24d0dc6492c89640bb870a20d405d473b8e32205c39d8328817710142c080bb06d225441ed858312ba064c3e9945f0faa22ec89641618ba25a640b08322906b160c05d8369080a16041e28835118256da41ac5d1035606943e791110efe509438c86b306520c9408283db02ea025c41a86bf2452252241ac52315550d8e1b1871906520414aac87cf102e1eaa1b1c5d12ca10c8e0d581a5064a28a4191416187b6257205dc4050b02160c316863702c21d541c1895107b6064c1b1895d01761f4e04c8ac313f50d8e20285810b0606941b140bb92a20f6c00a8023158602ec70e436387d20f142e8883482c3160c0c984050b02) (ReplayFast.packedGroup 6 0x15c65d81fd00523dec79f82111e9e0824795820f1e36017470786f91f1e3e2411582b326d2003c7868347069645fc874405d8cba0a049de81cb0022003c188830b03f20aac3138263112a07ca02bc05d01ee3dac0188f5f007a36ac01980291ef621fc3df819f00ae3dd20cfc19f1c4e038c79f419f80623d7c01e8dab006621fc3df80f71ed64a44729832d0d164bb479540f780623d7c01e8dab005251647bd405780ae394c972899a80bb00c47af80291ef6190492a86951ed600a47bd866d15a900f602e803d1ed5017602e8ad480c7383c0728a0680bb017478d80631c1e03d6a2d8f3e80c700a450b405d80523dec101805d10f6018a02ec03d1ed63cfc0188f5f007e00a47bd820322fa469ca1d88630992099407b88790dea067c707940700ba3dd48a980df1c4d01760e98831065a394c02e80f4833f00a47bd820300623d7c01f91a710c645f4360943a81ef00a47bd806380623d7c32092d8807b3cfc0f18a9c805303dc6d5819f1e7e00a474a80d91ca600f496480e5106500f679f80f71b56036472984b1095226ca014c03d1e5600a478d81b700623d7c1108f4f03fe3f7a014c0f71b56067c7318f6b25f206940db803d1e5600c47af80291d2a493c96180631f1a15742bf864b0a7a1f7403480f9105e0afc8be81b88053078433c8f89027e3b7c07b8dab033e398c7b58045211e12c401441e181ee36ac7318f6b044612c40f18f7483731c4471340639e9e00f407b8dab25f2018c1ed8cbb02963b7ca2782b11cb906de07b8dab00623d7c23a847908d63daa0cfc0f7036e36aa07bc15f037103d67958f890822390a01ec1e1007a36ac07b8e9502a604ec7a788251dbd00f60188f5f01ee3a5401e86971e36067c71389a31ca6022c5008f75099a3cfc7df8f8901ea02741358e0f283a12a44fd40f58f8a209c37d80f51c1e11d4a0e419f81a6394c035819f252a3daa0cfcf3f09fe3efc7c440f78cfe069c0188cbb033e157411b80f71b5601aca94804309f650041fc832101f20d54015823d031e09742d785a70b620ef404a817711a20c7c8f540f781ee3b7c0a381b984423d3a07bc19f0aba19fc03a80f7230e3daa07bc07501ee3c6c4128f4f0cfe53a410f80311ebe08dc7ba848f00f6069c22f805b0536394c25a81b8846f067c1448dab055e129411b42af851236ac0cf855d114e08de1908825046d0a260cf855d096213ec6c98320833f067c110c7691f1d06e67ba80bd00f603bca0e82b31c1e1bec7c4419f9346394c110819f1b563d3c33f81b929d2051c76f4223a85e3cfa0dcc1b910d908860cf8dab1e9e11d41108f6b00f2446c07b821f1e3600c47af92f71f1a1d8c7c742218cfe0884a9a940104e607d2110c9a30372394a10fccbb04163c6c79f804f20465724157830f224d06e627f8f8905663cfa0cfc1a700d6010ca00819f1b2603e425884a90056031c7ba82891ed5067e03594010cfe54a41fc90d706c2067c25884a91eea06e47b5419f8086069c035867f2a520bb401594010d2e3c6c0188f5f018e1eb4436845f08f215fc5688b9b035e2c7a018c0311ef6067c6d58f3f01b228320dbc23b1e7d00c60cf8dab006212b47ba81b71ed6078e27c899f1ca506de0cf8dab28a6128c0188f7a833f08840cf8f7b036e3c6c9278236836f067c7bd81b71ed612848e78300836f067c7bd81b703fa080479f8f2b0fd219fc7298f83093506de0cf8f7b036e3cac4d18e5309f23dd425581e184463cfa0dcc9a3051106de110819f1ef6121c02881b71eea49b4a078e271c1e19241358712836f067c7bd84f9056e394a0cfc221006211d40cf8f2b03c63dac33581b71c2e3e340dc8f1b041e21d40af814910f23d3c76f91fd00ea0d3c49941b98442067c7958663043e08d403a8f4f02963b7a0dbc1b71eea067c79581e31ed613e47298071043d06de26f84e30062111c0cf8f2b0442014410f801b224a04820cfc03108ea08843368209046e07843de87bb234e47f421f8447033e127c27184e11ed6389c707885b036e3b7c93c8f1a833f00c421f8449046e08840cf81b91e35067e7ba843f00f6067c37f8e0f09ce03a221fc1e10f7e21fc104803108ea088470b8f8d0c7e4b620f0c03108ea078429d8f1a83c308dc0f08220837306e48f3421f843e3cfa11ac21923cd087e10f8f89046a08de0af8f4e843f078c7b5815f1e9e087c11b830182923b7a11bc1a70442014407c834f03e6033c27f8e5283c700c424f8f7503c6266a115c1fd117e3cfa0f1c031093e3dd479f9433130900c601883690d1a0884407876e806308847a780311e36078651481b984563cfa018cf4f087e00c4795821f1e7d00c67a7889f087e1d2c110880f1f1a18fc65c866d1e7e08dc6d5803100b24b640f1887b10f2469c37a88630372078417c830107d609340a484f2913f10fc79f8237093a36aa21fc43f1e5627a46d5822100a2052476f889f25a601d41a7861d23764afc2fa8549240510fe79f89e91b560164018874b0442203c7c6863f0d1a127496c81e310f60cbc3b591a7083a10fc0dc49e984424b24033806d1ca63dac79f80e509351d2e11081fd13d23d3c5148f1b041e080c6d5874b1e5528a633191e693d307f4108820d040e36ac78d897b1e55266e37e8f888ca7194c4f4483380da26ca11ac21f117d088674a899b1452)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5860cf891700f22eb448783e702d2067c48b812900f206942e880bb02c224c448595851e1e01c440b826b1429067e03c83f50f2e04a4652419b80f206a40d283c3078a242c11788cc82c30f1c0948079034a1f0420686b3102e597ca7a83df119904a60b0819b122e242c1e1812900f202ec09283dd25fa025c5d68743121e248412681f88337058448b812926ba02ea0b0c1b7025324c40948199122d04a60b0893100f20fd43cb8129083202cc06b89210a1e33ea0b0c07902c2245c1fa87970b66063a0b0c199126104a603c81a9034a4b1c20c4127a7b6049c80d82011c0d049e10782031b8d03d61ee874280f318cc3168625034e069403c82d305b60b6437880f5024e04a40f081f50d9e1a8411189090df6148464b813c825303d4319862d00f20b4c37882d905b61894485890f0dc6066a093c0f50c6618b403c82d30de20b6431280e501b21b3c09390d921d613f473e412780f20fd4072812700f20b6448480df0c4a18cc36784ef0b6219ea093c07901b204a207ac6330c5a01e416986f105b20b6c312841d083610540e486cf024e03d407280df2292189431986cf034e16e40b0819e824f242c48786bf0dc635548a440f58c4a18cc367862d034e06ac0d280f51b5e39248a486a10ec624242dc832527421484a5a812682c313bc484407982c201e4319862d034e06944f6920f0c5626041df80d901ba1bc44b086e3050626fc28b813d1c06405c100891705ae08ec49f4283870a01e211dc79d137e05c635f823a82cf05c44b2416180f2100c4f6877502c226040b341618c5a189431b81ab07be159418a8161046f17440e8416780f218cc31686f1046e059c4f686250d9e0b74141896b2aaa214c1f386e3066a18e4428908c850702ec14a920e82cf01e44f683bf046e170c0b3828307ce0adc3188644856f24e487b82d110de242c3db948e8507170c15b416793da0efc20187750c6618b4312863703560b341ef85650de20584aaa82831436059a15bd1df081908ee28b85c3222508de03c86330c5a18940cc823b063208dc4f6898107ba1bc44b588530d9e262caaa86e306f2423211dc23b00f10a5606e9242847702ec09283dd13d903de35f937680f301e407b95b711921edcaf982b70dbe0a5411b83e90c66189400a8027033208ec09285d70d9e0f1c99583dd224a10243a180df02b2242470642b780f253f407b429581ee1b7c03c80bb063257cc7c5836300f303dcaf986df0bd60a5446088c5118e44444448845056e26fc28b870300f2238418c85c50bf901e635980790d7e24fa15bc12505720adc47042b9835206941e99425225a48a4359893f2d8e26b215bc23707ba24fc3a191e313590a5699d82af12c108ee11b80f72be61b7c31986250d9e1e9442990ea846f0c4c03c40f781ee57cc4e282af12e21b8c57d8199143a04949ae83dd05ba4bf406f829481ef57cc15789710dc63e2caf989c5055e03dc4b886e3046e0b742c087a51196049419a8322846f57cc16b8585126903deaf980f7055e25c207bc9c52be618b431282970dc608ec16e89350d4203dc15b80e501b212a411b90cb21b613e473f4237abe624d44e282dd01ee1da411b8d171e9a073457d42b7834e06940fa87691f6e3794100900a81ef069c0d4836906e20ddc07b89a513220ad61ed8e5c84771b8c34695f305ae08ec34f895d13c61454879888722220a543228a1c852b271405d82950c6618940cd895c855f069c0d480cd058d066e367819a855709349e7429b924a387a03cc1a9034a02bc03c42958356069413483dd071e0c940d381a50eca54ba144c9c3124a2fd2141c1a7035654ca11bc415056a0b72115cdbd201a3ee41008de68447069c0d290251fce08047084221927e238404c89ac843f258449f89ad049a0f440fcc6c724b6478a0fac1a7034a409c7f582011c25078e1e891e30d8e49620f0c9cd1b963e7c1048fe082cf10340b38816839b0f7c8a441c98b5a45220dcc951024906de3d186d10249067e4968ce903fe34520cdc6bf21d503de4938d1703fe33aa07ac1a7034a0ae44b2407987be0a4a038c5c30f8101ae0d381a51371018e240805680bb066cb3240578bb60bfc88a403fa51659e201ed36927921e52018c1c50a8500a61ac8355077900660148f7b00623d7c2488029006200fc01e84bd007e00640188029097200f200ccf3f00523dec00c86650cda199c7958f89056601e431e93e5230d006679f801901ba394a00cc0291ef600640188f5f007e36ac019843d1f1a190402b92210a720a0c01f8dab0032055474a92911c4e057c0a480491e9e46f476f4057803200a47bd80311ebe19048b6403f9e7e00a47bd806328b63c6c02b8f891f7e3cac0148f7b0cda00c47af803f0032017421e8f8c80bb1a9c0188f5f003219648b386cd04ca1324a1f405780523dec37e8a9c80330064707805700d636aa02bc0571e5607f40148f7b197608441078f3f1e9e017478d406b807a00a47bd8031052a3cfa02bc0291ef608241018dab01ea3c6a00ccf3f007a00c40148f7b00323cac10482951b5500660148f7b00323c6c10789871b5500660fe80291ef6006445f84a6803307f40148f7b19760064007807100d601e47298dab1ed608447a7917f00ae09d43294057a2fe07240e6830b0c3a187c15581f504c6225201ec03d1b56) (ReplayFast.packedGroup 6 0xc7c1648321137605a42c789a8863f0c7c3d185f1039a4c74479431f863e0f8e164816911e20d6c4e8431f85920c844dd85e902c610c421785d1101a2304a40931f12c50c3e2618022859317b416485d70c0e1e8c2f682c90bae18142858385064226bc9ae89410d8210ac21785cd26e2478a180c5eb10910b2619082c9060227e44e34301870a0b2416289fd120e05a418789e4859317b41c283010592058c1d0831f11d90b2636f85eb085a10bc15c82c910820f8c8a18508870b17b49c44377a41e4b9446e4365818a00ac637432186420d2c0b48ac313fa27e41b243218f0a0c84922878506420d2c0b489cb0be21b5c2ca89ea86cb272c2c789f086430d2c2858523064227f21b1c02f0b750c862f5842d085e0c821aed267233a1874007845886b716542c78a0286a74a1c48a94bf1dc50ce6215842f06710c7e216842f0a2217ac18f935e86a31e743f1434b885610bc35e85cd078e48a445b88390a22134a164c431085e17ac164430f8d7a10ac21785190abd05a62f8830f0a4a48942f88c29066a1bcc29281690b7a175c1a5897313fa0d361e3851124610d2e218842f0bd61b7cadb88c1101a058c6a0851111d90d1e0c98bfa86730f1c2e6833886870b9ca8f43398d7a4dca14dc44705361c64a4990d50d6626648f241698daa05a2191c51126690c468f186c7051b22dc41c84d682d3149419181690be24c7c4b18335138e0c3c4d7828d06210cd62928fd486671c643c086b329250c8e92188e2864356dc18fc6df26810c66218842d0e6615b218ac087288d0c4e2eb860486230bfc471430f8baa4632185c8ed2b1e23ca180c5d10b9a23b217fc6bd28490bb6218842f0b4a1edc3d542c9908e26f2163c5f526ad0afe15f90b108fa430a15fc4950912428a15cc42f0862203215bc3f927a90abe1e991848537176406888ad020a22e4a9c8fca852b1b9c99a4289878e526ca894283839238b404a426b85120a6a134c2c92609090e2f8819b031908f634c81bd22061cec999825b0e4a008a11dc4e11f6508be1e1840884471b04b4b422192fa423a038c81d108a205488783e90bca170c5c18070843f0334160421b910a221c88791112acd07fe36f90ea83f307e4084810d14fd07e652d810b1731018e10d897a802b00540314057802a015a0fac0150b0507ae00a86e883b7005441141cd802a20120e4c01511ad06e600a88e4802f005400b41ab802a15820d4c0150841069e00a8610834b0054274419f802a12020cdc01508c5059600a84368253005421440cf802a033a092c01506c902ee00a835c80f300541ad406b802a0d42032c015067100ee00a83328057005417f4027802a08f2011c01503d500760158015802a009c3b4803a802b0054032803b0706049200ac06b00f202ec4eb803b02ca009c319862d034e06948fd801504d21bc4aa9401580ca00ec0b2801503520074011831907f61472032c079017600ec0fe8165072601941ed88d880cb04a405d8065055e069c03c8939127a07543718ffa8253009c01d80650ebe0994a55801d017607f400a81a5004e00ec3b481a700f236c404481650c66189436787a5025217c429286050baa2422094c0bb00f2069c0d2905b1f52080c7fc406580ca01ae03c8bac80cb007405d81fd002a01e4013803b02ca1da44eb83930c6618b40d381a9034a008c377879d0f2614743f0403b833e01e40d381ab00ca0d7c01d819b0251019601d83f507f604a201dc079034e02ec0d28937004e1d8c0cf81fd002a00740358fa11fde40e404484af09521b7423a902b007651440328758833f01e40d380bb034a24dc3ae802682cb009c05d807902ca1da44eb4165804e01e4209879682c305ac719402780f2066c013412981760df41ba8992804f02ec03c8027084900ee05d8079034e06947d18ff303fe40b2013c03b004e04a405d8079034e06ac1fd83670ec2225a013c03b017607f403c81a7002a009c0d2816107060d341a98137023e34247d688971b7e41ac0e684fb0e46158c8284161807604a605d81fd07260c6c17a8369017607f403c81a7003a06947d69001112e36fc34d90690c9a4b2425784a920d611d482390510a7a0d0a01dc0bb03fa01e40d38015003a06947598fad112e10946df803b0ece1d84834906b0606150432687090e4222648d4808908ea12bc9039046817701e40d480bb034a08bc0cf812902c206e403c86330c4a059449f86cf291106e62fc81610f4a01e45d686330c5a007401392870c7204e437881b78e8a52aa0dac3ef2239067e09480bb036a175c03c81ab034a049446583dd064a153c0cf9224836b05844df8079153e05920cfc6250c6601e454f86cf0a462424832416180f22a7c20c40bb80f2058405d8ca507ea1e5a05dc19f0252058403c80bb1e8201e40d5854f26c6059205dc12902c202ec03c8015004e069408f81b70a9e1e9431c8851036a1d7c0ed41b780f23d020cfc8e10252058403c86330c4a06940cf88e100f2226c1c78834817702ec03c81b70a3e23620dbc8e100f218cc31281a5033f24fc36786bf128e24ba0b0c07902c2066e222841882c301e45d688d302520c640928ac3119606e41ed8221043d04a60cf8917025201e40d481a5175a066c48783e702c22334117890b049a561465188172222478c490874301620f74121960b1225)) (q (ReplayFast.packedGroup 6 0x287c03385d1019e27dc2ec8193078a058c0c38815102e0c8439e8a12830f05a40028a1f00ce046c4e081930f5505de0b4811b1382019c0c983c502c610c421785cb1fd23e42067c169019e046e0b48005143e17ac0338163086210bc2e8811b108e22bc4639481274e44b44b689a112b20b4c1eb9348823705a40028a1f00ce058c218842f060104661fe874f0f3500160b4811b0db2061c4e0806702ee179c5098193000a268409b894313562634ae08a08800b05a40c389c100ce064c2e886190c2e0014309860f0c2a0f941b98119136e5a645fd828911225a020bbc0670ba2058c218842d085e0b2442b411b82d252ac39787451426179c0bb811b0dc604ac4b680cd09e9061e0b482c514261e7c3f194630db21cbc0bbc0670ba2058c218842d085e179c42b811b0f6604aca7585088237019c2e88163086210b4217884c823305a4067c34b1381019e0b481db00ce28244808119019e270408d817f02fa169c1ee898d06f230a44b683e718cd046e0b481db120204640338a09020a0bb41d483b30806060c50f85a70b56046c4c68111022e05dc2c481871426025401d42ed820a05a40ed80671412240408c85c905da26341ee8111022e060c2d3828d8832063a067c1db02d2240408c806714120fd495a91750b4e063c0c680f90b12284c1628a1f020a17240b481db12020bb44c68117019d04660b481db00ce282408c828d13820b1c2c48a12858f0fd42fa846313e50a360ed816900ce282448085c901620a344fb4177819e062a08dc5c905d904660b481db00ce282448085c9023227dc2ee9487131a0434176411983b605a4480809700ce282408c80af12b104662e4831080cf05a40ed89010bb6019c8a589c102fe31bc4fb84210519019e0ed8169120210b418480670232483c50f406782ee07ac03c807300ce046c0a281491b3d046e76d815b1b1904660b481db12020c2408d898d0232044c1638a130632268420a80cf8bd605a4216842f017a033c212896c858f05dc08c83b503d601e403982c6861305a40ed89010bb60c248ba89c0861305a40ed89010232044c2ed83090892284a184c16903b60c244fb8901023626341bc842b085a163c4ef84470822435426184c5033e00ac202846920da3be43ad85672141104629091e4880b05a40ed8901023626341bc8405023210ac216802b033601dc03484b920da1a7c1c9433b833606220c8c5f500760642184c16903b624042ed83090d8e43e44ac430983b605a41848a1302d2076c235890086170cec21943098bce1734288843c83b7076c2c688f90b860c2448382c50e8a238c0cc94ab0db2145c222430983b6170c2c688f90b26165c47385e5093e23cc2978431085e23b4185959d0e321cac08288db079a1dfc45788b5109220041d2830906f210a215cc2b90673145cb3e4295888e148486a84ea83b70a540ed83390b26163450782c514050ce60ed85c30b2616344da8a0303324f944ce83e506725a644f580b9129d076e0ed85970b1a104425241db83b6165c2c6819913520ebc4dd41dba656170c2cb858d094a17dc20181db07be129c4dd898912a60de4254c6bf12ed129e2fb83af0e8a14bc1bb8578894b27941d78a18888b111487b44a3880607d2176c42b08621c7c9c592090a890a5614a82ec893f170c2f2850f093d0bb62c682ed094627c40589177033226ea251c2ed0bf617942e1849f8d7a10f62158431085e134c41c88b728ae1e02176c2ed137617942e1842d085e4e844f8850f28ee2194433910f107e444499d85030a02478c4b480bd0db247744a942ed880a17943c285c305da05a43d28cbc87370dac14442958b2e0e6c2c9842f27ca26741f6843d033217ec4da89f3042e02f414a8966887b164c9f2899d07da17d42cb89d10bca170c2158431085a10bc21e89b507ea0634095817910ca212424f8caf1956057c2518c2c893f10ac218842d085e200c42483a5195e32f46538cab067a128c20e839103a60174494443d87da17942e183c706e643c438b93f7103a2114563439b87360fb49f283af132d0e6e21e852f0bb617942e18431085e127c40a8817221e2124888878b07361dfc39787190aaa046429785f52bd20ed49f8803a893f4cac1d7897f093e26a21d7c5f5265614bc2ed84a5222a06042a9817f0e4e0ea41d7844d0a8e0634047803a894b17d4297811302320ed49f8803b003a119c16343b58bea14bc2ed818b031e1b9401d83b524e9127e0cc8432893709340da448187be4d4a235c5db02260464224c5f50832062c22486e4851b05a404b80af051a1b1c4ac446383d60632224c09f007509de3cf82768673146c19c444590ca20fc216842f0bc6140221fd4e323c510f62fa831e886f14cc0988111223d10a6471816912021794216842f0bea0fd40c78217017a2354212c6e72676210c284428d885610bc1469616884305a42e185cd13ed106e20c86da862310ac217831088330324062801c882b09cc1fd85db0312063c09785b103920a0c1b24273819209ca209c0d5269110462fb831e87c70d6c907436580564aea18cc5e907da1ccc096831906de0b84404435b81920d9218fc3d907ea076a13bc6d104ed0b263d994970a1105a618f8539059205a41f1835b13b10f8e2c4831e864310c421785e910910c7e1f18321063e271c51089b4863f) (q (ReplayFast.packedGroup 6 0x1b64a3b886510ce20fc3e7850108be110c2f1873b051228e2252c5e316aa1b3c52544a18b8600143858a730b262f8429793f5176e12845f386e718a512862f187750c6e43dc43387cf2222556499c88ad020a2e3438c85570e5614bc2fa84030e8a06dc31c8579055e1f2434184a10d6612943b7470b8b8600142ae85930e7a14b626085e328ee2194433910f0f9e444499d8a7b02c65094456955926722124361870b020e14b239ec4c10bc617d43a281b70db251dc4328867107e4444280845f0af214bc17f8a748e770f4ca3e8f91162518de05580a10c6d1cd62fa95112a961b6439d46db88da2fb235bc03b031900160cc8004830f06dc36c81868af70f0c90045618bea14bc1d293f10192035c1b2443f878e10fa1dac3d123b508c639a8bbc800b00142fc8231072e1e9202bc5f50a5e176c1d7802f0b760e9406280c903761f9402b43a58bb617d41da80a90dc90e5e17193e50bea06dc201920f250e1b64aa480bd018a04c40e4836505ca2edc5c6854f17c10b9636d88412222164caf58b8e84634f940028231176e0b8c5c6854f17c2165c1d78bd6846300149f28231072e159c1d283af05ca10de2cb8b52874b4f942b382e50b262d5a172c4c10bea1b9c99a83a5017a02a404f82e4874b17d426086e7266a02f40c7818b0ac20ea401d817d0086056c3798e12872f4f945de82e3172a153c5f683af0b2e2f7a171c5f5086e0b8c054809f08320b9601d818a85c717d421b8117083600ec20c8560800b00140db920f0db202f40ca8a730bc623a435e883f110a1c0a002d3e50bea170c2ae819514f629cc52588df14ca13042f183ef0dce1e3499a88c11186231405e9111100e1ecc0c585010256117c0ae859314ea14bc2bc857b0e5e0e5c1d282e505c60d043c0880d0f4e077435b86c300091cee05e86da8e6b2fb42a78b948d5b106405a411787ba045c0be45778b8617f22b0c18f0766158437245718bea11942b885770b7652ac35686f082e70f4c0b947278ebe4ada2bec75f0af91c9609b87532bd11c8e36f8c5289a7444426946cf87a63fb209ec6cf02791c46023845c89a74d6c26946f58b861bbe28b846c8dd318f4b2446dd889612da36dc5e326a1196632c832a8d9f3fd410190528d971944ae34625a5321892364c2590129154e02380430aa5189631286f08d3716a42d392028d3304f434c8ddf0402401234cc20b1b851a5e8e785788d2b49846b781571b351a2e2d385b109e11a2630e88aa8d0f3d1c6d082051e4919ee5a58c5316e919b6987828e8cd70a4432e828a8ccf11b455f4307860e1e0a329c49d092237aa325c52f114519262598047097518fe22a865f11fd18e6297857900ee49ba31bc03b250d18ce2f183cb1fd9141e22f85068b7f17142df8a748c5f57a4067c749019d02de22980b709d918b62f296368c2b1d4c30a462b889a12e2314c0472261189612d82908c371af4b0b461985220a3c027822c8c2f1874310861f05e647c230ac6150afd0afe95182bf0de11856a5592e509e9184e35686118126131a1b3c8b306cd183ea6c828a8c072074422947886870e0c1a145b98a1617f21b3c2e706cd169636586c90045168e1f484328b3f071419543278eae1d7c1934585a9ba1b322c1c0072a7916069ef894b0c06425a2b6c3e90acf0fbcb4840b5826a00ec1168094814b029405a456586e60de45c442bf85e653720cfc2bf13e9033e297819f019e1144b5840b5816a00ea2b0c5ab012906fe1ef81be896b0eccaa4822c867b075419e446788ce12d22aac28b051e1944986430987de0c222a7c36f0ff9127e3d7849e8a8f1b9c88c933a8a83164c60a40fb804203ec957453b8dbe4cd2089c5310225147e37192508a130dccb40442b80ea10aa281c6e311d113f6344875489f71b0438141d98eda260c0ec877289e71b8412685a3115d13ae36f8170885f0fa421744e9889613b2257c4af05e5139e9d38b0a89af170c2fe884f23c5134e3e7910c8963294453581d5145909d613a827d077912be314862f0de252aa256c6bd0d7e2c9a255c3e907ca2f4a253d5d51e8112969fc8e2e800b001442c449f800a186a235c0050f5111a6002873488c709640cd43f387e60f5c12b92ad1cc109ae13589c288930f448954395872a4d7a046c3dd011911162e8933888634444b0b843123fd10f61e383e7080e205cb4c86bf049a47d4218c59f1231019e1e38066885f0f9c5bc442d87d623ea215d4ef225204e2214c5e3059505c61e88170884b1e7c3684421879a3fb2199c3330efd1016173935485df4514145875105de09ea1a5c5e522c907ce9e381f300ea49c2190c6e70935060689687b9045d02362eb92fd030201241fd8243011a491a18cd1e326264f9a188c6bf0dbe145c88943098dce143c99f430187d243f4a4042ed8db2142c3d842cb87ce4782164c07502710ae628b86df2ccd00363e7911100190a862e1969885131afc1e880f38a2e4612006c00507a61744aac8173245203cc01a800c8227044cace407180e21eaa133c26728f1076e165838d243d061e1e391da82d3200c3fb83e503aa0a8208dc6870235019e2f18fec800b019c00285c502c6178c0b482b882ef1cacac8416980ce0654002411ba30e474403984f4819f1d2439f8022800b05a40028a1f019e28242f58176819f05a408d89c1000a) (ReplayFast.packedGroup 6 0x1b7c02e8a6b07da0d2a02ec005032a1cec1698c2910aa16cc09583f314821b042cb815d02b6054454086d300b91cee36f851b0de60e1c0ae815b02a205148428de51d6e3bd40728043220a49722c8d3a714d5086606682d307ea0f5c12b8e6123ba1644374915f22ba0d1410c8fa68d874e9c36143958bca51e44328867221e44441ca473583161c2ea2780e68db70fec0c781890b4e1b6a184c5f90612207c05e84148dd30334ac488548db709cc20a812f03924494073804302fd1b3e04080ea8d874cec5a6469bad8214d234ac5c505711a1e1e183c5147919ee0d7826c8683200c1a046678b82066415c464f820a10ec7d740058bea30a40024637810e03c2319c89301cd18ae0d78fa88873025c9cf42ef87f20f7c12b80af059a0bbc21c44d787120b440f380872ba1108626b842115f1168e1ec90ed244e072202ec387220a378c75a8ef3010a4972002c005058a0172283c6e302e1117e1f587d280bb017400285a30a0e117c0ca8a4d05c617d49f28b3d063e2d242a78b688a0f168c02e8005032a2a3417185f527ca2e9c18f8bcd0a9e302a22fc05d032a00144f983f50bea06340988419017a4f94aa483ef0bca168c22f81c90dce4ad43c68043009e014446287fb0f6618ac28382db054a494458481d51545141e1fa85f90186240c07887690a0d18ae1ec85f905b2155407885078a16149c28384b888bf0fd41f7933b11824444322888b147a117c1eb82d927de165c2c9841f14fa2a1c3b480850c55168e02e80050b4618cc0ca8a5505c617d49f28b45063e2d442a78b748c67168c02e800513e602f49f285f50a360654319831f0bca1b7c47487b3118a4e9c2c98b4a8c674cf452445a3800a01742d1863313e602f41fa85f5031a04c418f93e52a920b8c0e484190de64ad48ba85e30a1e4704021804f0b521b8c474883f110a13ec0ad85970b261ba46f88dc91b762f440ea8faa8b4701742d180048c6727cc05e83088b4727cc05e81950b460c24522850f2ad9168e1fa85c107ae0b6420f838d0612298c1e6850f0dc647622cec3d7089b0b649a4405d80ba00142ce844d000a0b1437985170dc627cc7b980dd1e75167602e859d0b86145c36f8c530b4516762f2800507de1b9c3c688c50f661bbc2ce89f3017a145c28245a3a7ca2d22226c2c516dd0176287805c875f119434d426ba47605f202ec3af0c9e00141fa85f513e64f94062818d0076021402e82d905b6037406a86d31eee168c1358593089a2aba02ec005075e0b149f285c100ba164c5ba86df0cf501763278005058a0ebc1fa85f5031a27cc062803b010a4f942e0852f0dd2017420f95d107ae1b4c2b383f5083e0f5c2fa818d258a0b1c0d98a11153501761c8805d15661c8c556458b8bc6162a1d7c005075e0b144f986f301ba18da1d7c64f000a0b142e0863307b24d241fa85f513e60ebc062818d0186240c01d83910ed202149e3966508da593a319c005058a193c2e083f50bea27cc9f280c5031a00ec042866708da595c4b7877b07ae107c1c68391278e18ca333c64f000a0b141fa85f5031a27cc062803b010a1bcc9f2852f089a1ba49f68633083e0f5c36986e30d7a3dfa319c5c108da0e4402e86670c6628c2327c0050bf20b1429386f31ee6165c0ef46378dc63dca316c68529d10e2e16d838a8c2b165c2c98b608c13178ca3c45a383fa4f1c79a841d0d0d128628884a082d30dc40b442958bb20a5211ec38f0479160e100864e8aef0de44ea456792ea1a522b2c1370c290c7618e85828513178c144424387f6090a252c1990b4509a612b8268887f100c48d44299276509a000c203000108c61f383e916dd07d61b98230830f065453840058a2e0012083c25904b6131a02bc373087d001602b8005020e061c0fa8b6f0b860fa42f285fd10de1edc21990f1167a0d0c5a441f58bc607d42bb886510de443c3db933b094a2caa0fac5e307ce170c2fe886510ce21bc88787b72676523c2198adb174e0b5c17181bd29ea2a320c3c10700ae00140c385c30bc617f443787b721e22d24392859316d1061e02b80050bc6170c1e382ca820f015c0028107030e10a40fa85c10bc651dc43787b7078e135c8788af715d60fa4316843308160fec09b872f14162ba20fac3e703e910a60c3800500ae10a42e085e328ee2194437883f0f6e1cd426b85668853001402b85c10bc651dca73886e830f001402b81070b8256ec17193e5030e5a2c0fa8429103a21142fe85e52ca910a621990f1167107d69f282e30b82178c30494770aca21bc3db83c70815061e98885ad07be02bc0be93e505c6100c943920f03ea06dc098804f00a2185c15f866d0c4e0374366826a820f061c21485c10bc651dc43787b7020e295429683c707d218b4219840b07f604dc3978a0b148d041e2e085e328ee219c88887cf10ca13042ae816321ea251499c81072c2e544c42486c3123d134e1ed84d28acf43c45754429878e1704214452da1e22922252c3e72b09110e4a29339167d0e5eadb8a5484630f14ad240578b8600141cb80570a5a2d5202bc443072e170c002823100ae15847bb4397872e110a118d3e505c6178ca3b823110ca159c91f44a18dc613ea221c5c3000a178c25284a1088639cc588452d88da2f9a221c55d088618dc29c852c8c6f164c36d44438982178c2fa8745036e)))) (q (q (ReplayFast.packedGroup 6 0x42942498dfe8843466c1969638882b30ac45044078d064654160431d87de0c72202c7a327dd0ede33683b70cb10fc61f3882886a71e743f189f90bae0d4a1cdd3ab05fd0d4e2fb84030eea0d4a1b3c6bf14790c9e0ee8367067a00141cd83dd0eea100c2fb82c9250e552490794bf12fa150c28e81a501221f8c19394aa873716342e1839506ce01740028bc915122f8c1e3819506e6477cad2439583ba0dd6212833c83bb0d9c19e877500ba001420185f706ea09ac9438c29241e5524095897d0272128c08081dd033209dc1a085db122a184c3f19253295507761b3833d0f0a017400282770b1a27bc5e48ba317c62c9c5b585c306de0fac9fb839b11ea1b1435c871b03ba11a440c4375867a01741ba8199032a29cc3cf87e327de1b640b88a3c86eb1634002805d06ce0cf45e48a89174614d408487cf102e43c45f1879f241e4a1c4ed8e9686830d045f14117a50e09cc907812f0392045c20c436786ce0174002858d00f2164c60342df8e5e0b7a1b3c33d00ba0d9c0cc81952aee29ca1b3c00500ba0cf42c685c315121a6c5d1834b05122c9a1a5c7472956279c34282e707fa1dd4717433d80ba03dc002858d181d03de02e8005067a066407b858d17c50d062c48be081ef0cf402e800506960d042c68bc907420fb407b8b268697001402e833d068216342f2800506960e542568b6b0a2e52121a0c1950b1a2a2219ec5c300ba00142c6833d15120d0415c8be286830a24593834b07410cf619e807117c50cf628b90f7051211b44338b2716d60f5c16c9158863b1b849d2431987b60c261c18404860b0f0c1f3840682070b84111407984e61054062807906ca00ac1d580a90392066c081406587b60fec1c182e7270256bc19294dd29f60c74032831885cb004c15f42c987be0d9a033c4030eea095ca7782cd019a44a427a82c90579017602e819900cd071e096842c80bb001402e81c705ca0c24182858d0bee100caa4920f0b8217e458a80c50d8e478c45b84c10a1e20e426a881f012e0d92184c58d000a01740ca815d04ee2604943812b0bee29048f1879f2aee4c6c73588af14d612c4397834085cb071c00282e50b1a0c22172c33d038e001417283090bc2143c210430988722c52172c05d0da61e7ca5e41c7838e0c24172800500ba0c14aa383db015e128c0be42e5838e0c24002830500ba0014add826b241e02f428b874729561b641724305832a0a0e2c68a76838f0c1414181c707b601740028367815e4a1c907897d004e05f2111c3eb0445071e14181c7067b109402e4283860a01740028309050609ae05783df250e56ec4be826a85071634141430993fe0172182c305045a0c2418281c7800a163419e40bb837a1dd41ed8e5d04b20ff417394dd038e071405d819b29560d9c27a433d94ee146c17f83d30b261af445c8fed17d21ed42d095590c9e157a184d57700b90a0e2e0858b05050c1602e830506121d1ca5586d900ba56ec28b920f017a0b92184c27700b90c162c6805d000a18242e088670f9e0a0c1eb82d90f3e0fc2141ca7726722e4202ec30506120174002833d050616345e98b3506e60f0c21585e306e910ae0cc84ab081620744228c290bbe51e2141c2830b1a02bc21542838b1a06645d895bb0aee30520d3c0cd185209cc42a85a70b6204bc14181a6867b001402e8309060a163419e8199166a10e62f1853e86eb0f0c0cc85c1085e146c8f0422d815e0f7caa390f902fa09cc2d68111045a397219ec58d015e178c1ba833d176210aea53854086eb10bc06682ee867b06643018432860b0c2402e8005060a16340cc8a9712b62cd2182c33d0b1a17040cc8a9717a60f141b995a5060a205a19ec33d0b1a2a5c17383db0332164c60a83830e564d549ac8817291e2b9219ec58d033217045d88a970b164ce218cc46310e10c26333805c860b444430d42d5878206bca5083a30609099e1fa82d50631088e1ba833c80bb001402e822304ce16345f84267800a099c2c6830886330e44481430987422cd436083091852169c8ba809706310c2659a86c116f2150425090ed110e025c632426784e6168c2c6854084470174002822304ce16345dc830916b230a42d393a72622230458a911123c50c2628d85f90a261b84462888909f62c54add881e84cf088c02e80050b1a0c245ac86df019a0bbc0b88b1484471634002805d04ce088c1d0851b07b2170421c82d3185221549df85a712fa452ca2791bb00ea087c8ae929f071a48ec29c815b08561b046ea442b89ce204c21544398742146c2e081e50d86230446288371112164c27d842b965a43b426080970d7a13521d0c3f5015e4c4495a85a72a9246ec0c642678b1a001402e834b04460e5437981e5070e1b4c0ae86bd2119088e02e85e50b820014111851b28f22194433910f107e099c2f2947910ce20dc432910f0d8630a410c85a709ce10e48ba42238bca17041a583950a3651e44328867221e20fc133851b0b8211b41118af2872b0b4c06686da86970f64226405d8b1a0172133c4c10dbe45349af85010ad20e84406405d8b82001402e8bf1152e0fd40ca85e328f2256c4338b350f9e0f5c16c9339083e0e345d8405d8b8200142f2805d14ee146c0ca82670bfa11b458a886716b20b343e783ff019a30a442a8257267216cc15e842b172101760028395032a) (ReplayFast.packedGroup 6 0x2f941e38b6d0462170412681e38862205a09dd4d1079a17341038781115e22ec3db85c1162e2d6c3168bf28097047c09d804b05b20b4c5818b2915ea2cdc1e6850e809707f408f860900962e945c98bb3078e173435e9670809707f4304813b023e012c16694d116522cdc58b83cd03d9012e0fe82dd023e078c0fe86090f4a0824848820903fa18243d2804b2bc2424a104c1fd0c120e4c1e6820717ca4e3c6084207879a17343c088af1176443c3db85c116b62fcca8795ec83c707f430495310782170440b911127161af46088c092b761d2a09dc11f04ca1b4ca68813b05a6078c1038ba516862ecc1e8831d23c5081e13294d10da606bc1bd820683c707f40e592352bc2078a103cfe7083a3ed209dc26529a21b4c0fe87a50c1242441c9813b1fce06bc5d28b931766498c0f6c5cd2ce104ee0fe9307260639a476a90e31c2204ec1048f0b069e40920f1c1fd260639a497f90df1c1a0824810417b962e078c5f2411fa50e083c179817b023e0b6c16b82d10f0653440f68207026e04cca6882070dee1a7c238876d0f5e084403c879684231d6439d83f0840f16ec6f190830b76344c34f815b09320c120f6c20f023e0b6c16b878305a205ec1798753250e081c44181ed03f652ac44187750de21abc01483e100f21cb43b7420b9bc63d2c0a68eb4840f53440fe85f7048a3c5410385bb026e04cc1fe8fc1096e1db42c0850d0ef60de45d242079bc6422471d9083201241cc32084cd0e1d047e0bd820f250e047c16c89810da65344907820b040e4c0c3f48e4884172aa456c8ab10dc614441da4207840e082ca74861d0395047e0bd82f3041e1d4c94385f708061d9c16682112a3653a411c86f7023e04dc099826b1dca4f8c4bc426b880652543ae82b106be0eac149411f841e084437b92870ece08e416685f70806546ca7486530c1205ec1798357023e09f417295c8823f100c72486992a6209ac2ae8821023e0f7c15f411fa98212bc3a485a1023e002402881d52a6e14e48018f9300fa16648b7956e84d709ac4be925d095f53043a485a103aa54dc0aa8ea286af083c0bd928708061dd41ab879104ea08aa11cc4030eea0a1413c8651077a1b341ab86a7295508463b382cd0ca605ec9438211026608e40fd88bf295508e6943820f02f61d9c1668653042204cc09b860905e6100c3ba8daf1dca09d41ab94ab1f8231ac25b876c84230b34107928708061dd44418daf04ea03fc1ab84ae82f70bcc107928702f60b3416c82d72aaa194c1c99495026e04cc3b48fc109761db403e858f0f4e1434606417b84220bcc1078753250e1eac3b382d1047205ea179c0dd241d05eeaaa83690f120e24a6884030eea4a8c39e84bb0d0601dc37891870d5e15c441085bd05e60ef41df83e102f64aec3c594c126f51e26a6891d10f111eae94384030eea107420b920f28c61f8c3cac0912b791d9e2fb8c2905b9084694384030eea1e0c369828504f20b641de83490725083e06c920e840f1eac10782070422371a107d01b040a381a105c767041e082c1068e06841f378c10790888ecf3ed47ee82111b71194e3ca876688571ecc329842a8f67122c24b84991bd91ebe6f19083090641ea3d6cda502aa3a3a3d5d0891bc6082480447a99d0205246b747a79bfe12146fa47978b2a163c60947958d7a2b623c9c05108b11e2625d873d8f121db2304c7730e7a2b2a2ddc5bb0c122e4a1f8c37916062e941f88b428f172e4c5dd854f17d51cb695192b90e591e2628a8e01093a433a0f1cb5b049a078a3c2cb330b0e2cba040c08501020072182cb21173a2f145b2830517b91e0e16b86d28ef714445f2477386f60df45c9476d96ca2fdc1a68bdc8ecf2b2c55e8ad915620f9c1e383790a7d1d8607c92148eb74f1ca5c80e88eb3568c5ee4757815652ca3a9c0d5241d1d3e1748419241d16865c38a6d0b422f2a2ddc37306f22e1a216cfb30859041e08385ba8e970fa43a4874b03261cec53083c12a391d2eae5951914c11d265b68a530b422d0a39fcf152bed000e73480028e7b0de455e473b86f2064c53046c78372168a30dc3fb04e6062430d80ec8d8b497c73480e68d8702640ba4141828205640a18d90828337940a08ef48d731484a574677849a06d405e94850cee58ca35bc07b0a1603a233bc50b27b1199e1e793c48a070f3c36080990a061fbc9ce465996f62f540ea8ae68c9f14bc2a8462d95722eea19dc3fb0675186e09781b885bf443c3fb880b05be1e22075c0870a4203aa309c44717b918261b78bba8873025c14a425f819a0b440f384392c4e087c12f91608c0743fc60b45fd9e2a4ec427845db8a2a21ca2e0c40924020fa45bd4119a54604622d1c4ed09de114c262801c8b43173c4db458bab6e2dea2b4c6f321d50dae1e3836b086259ba2afc69317b9150e1f4932686e305a41b889b08a7f17349bd43fd87fa57ea0d1c3fd238620ac316879a834306840d1880a83ff1e1437981fe8a3b55148f1451ba78222ba21fd201102a1fdc401843e8647130436f83228a1f17ac8a743538c760d4a280c7f7241e02f492844fb916e44b2273c5f50d6d12c663a8839116e5092255c5112909128698885a718510a1e1e9828688c70f74a4381110392060a1f8c5cd07e10c161f3836b05c219dc182444d859a451221cc2d1260910b695e82928857)) (q (ReplayFast.packedGroup 6 0x5e42964157835e055c0cb825084a70a245784197832e093e12785210b1a165c5b142518b1a164c5b8424f8b1a165c14d8b6282af06bc0ab87750bea1d140db8213036e1d1430a88210a4208ac04d9299053a02cc23286490afe4adc3564157a7ca093c87a968b078a065c1288157081509462e291de849f065c122c5c52d8108e604180f0846352dc111422b836e1d142908821042a13d409a81b909da112c01d84c502de098427783af0de1085629080c9083206e42744213a36605dc31c87c9256d084609791cc841317e43d286f3066d081e12c816e819f17d4395862f0a5e05dc06786970ed504563958531022a15ba0d7c199035d075e2838a4483630a245744179903a21140bc41af8b86477c8df41698e56561a024d25d0092010c073416583ce0fe41c487471f32589c9eb82b72bae059406380cb01fe1a7400e8083048d058613293b2816f1dd420187e328c6483c3ca928680973cbc0b08ea48007012c00182d927420b4c16d80b702d22c0c5308b43157a255c5d94169816e000c16d82d300964e8416c84c92bc205a44aa8af51552290c2e88b37079a058c1f7933b1182230c46287cf22221fac4449425115a1ad435d871b035e06c417e82f906060e9c0ba8253012e02743e1846b03ae1a3c2a382150e0a02f435b41af8096000c9d082d305b602dc0b482d914862bd459b933b11824444a1286b327162cbc0d780dd01aa19bc0998515164106be025800327420b4c16d80b72bc205a416c8af5166e4cec460911127162cbc2ec8aa90de60fd40c785b1035e3fac20e837b1f6d06be92f85fc82d305a40d7912d021e22bc3118ae6835f28bc54c81af26761fc4475416995622dec52981af268e44b41cf9390816f000c16d82d300964e8416c820f05e61eac90780bd016e2aa45178ab10fa60facabb8ac4821f0f2c8b140b78f3e1f8c459809b0e7e08aa04dd2990c3a459a001c04b01362e4c1e68003059a0b5c05980b916b62b2c53c85d1040e02f406280c901ba03640b486e308064a1c10886b3216a10ec05b8beb27161c7c08788af116a1fdc42582a50a8a0754294852b17764fd45f740b7841202dc2f384e717dd08462fb86e30f02444c45788b70a2a1fdc4448bdd054a1c040ea868d17764f940cd83fd08963f0425b42078136012c00180b914f20b5c56582cd1726483c0b4cbf30f4a2d6c37186f326762304462911111124e2ca128beb0d6605a428585210abe1c120b4d0db216a1454309400381362e4c0258b17000602f406680c501ba036406a82dd16b60934371816917e617ac0da4169a50e05a453c83e317d616242a7957d17dd05a65ad86e30f6214545ee86bf225a1f4c45788b707d61fdc3f9888917760a9447587010336074c0d6868d0896091427684b728465552001c09b17262c5c9078bf30f4a1afc36f85eb00062b2c1688b5b0de609341f794811ac207b4460400381362e4c58b804b241e1e9435f81fd035e05a416e8c29042e169c2d880030bfa03941034209a38e111c25f8bdd0d26145428284230e0905a635f8097016205a413742079fd63f9c159962b03c107b61e6960c82d329e43f984fa8007000c074413b879a44443f34133888e04cc8f2409b8136012c09d80b914c205a40c994fd176505a604d813b009602e45308193013604ec1668b4305e6483c06280bd250e04ac02580b914c217441f382d7157a46fc3e088150d6605a485a8b8703364f9422996248277026c1e3813b05a22af44c08773271e2eca09dc09b16061afc1e382dd16860f9c09d86e303da2ecc2f593990cee14540438b9c83db012c35f83e3241e2eac05e85c90a3e22c43c0413b96860f9c530912d115e04ecb0c8bb28277483c05e87d28267130c276959b0529026e025809b01720de404d82cd009604ec09983e7041104ce1e08c67081220544018193026504ee025809b081e205440b88030f9e44449c583c1088a04ce108928702560bcc10785f708061dd416b82cd14a628bc54885d9020629b4099812f02321b1c2d2828504f20a04a8d83bd00520d246d7409b8096026c10382d106f226041e081ed0d7e064c1088c6f020a084c204839d07d25764af8813a8427205440b910f22f21ffc16a95b715cd08469c78a98840f026c02583790782084c10883e72402319c40a8817221e081c11c421184220e74a6095f100f22dca108c3c118ce102487d82108427084c0c98a4284270f0410483e72402081c40b42098326294a04dc3790782012c207881722224e2c10482d1013626043d28f51072601e4301409b881e2054887809b130208c204dc40f102e44449c5881b11121fb43ff91790782132435f88cf0efa28bc47e8a910e321c6c38e81af05aa09bc1368105006a0944127949101362a0c3e1869308d6586c1094209881e205c888938b102a443c1048211087a08e659783e3046356dc59b421196e60f8c2c54209841208dc5214209887a233c52942078d7e093421841eda71e2cda0bdc35b074904ee03c8c16823f13b48e38451061d012e08f804b02760b6416982db15522af456c8ab115ce0f24287413b823e04ec5d28b93184e2eca09dc11f009604ec16682d129a22aa45658ad915ce18241e481ec8277047c3d2804b0ca60b5c3c194d11ab204ec1bc8b1717ca2d6c5f9817b0792478c12683ef0a3504eea68813b1652) (q (ReplayFast.packedGroup 6 0xfd497743158a5613040b192e111d101ce8ce92fb00e60622187c7c7233a0c3603980e686130be41698c290b62169c42a809504e64d24097819b075a06e4229821d22d213c2182c0cd05a6186a181c52106290bf62fb83fc85f32604175c59d04310b96064927100d203ba16ac0252b822dd2165c5fb1f15048e379812316b90b1e2b68b5d07d62ef215fc5e30a2e0ae41658a54856f17642d142b18bb21b1a157c88d0f510ab6960842c85570f9c15142a18bce176a13ec5c926f90596168816484eb001c13a41f5832607d2104c3d90411081e0128b42814f029c103425d85ea009205ac1310169093e37086768443171ca7686668253088409494aa844304a443541ef8d7a2c420eec7cf0671076e3228a3e83b3141c58c41b1a6760e5a09ac135064d05be0568521010a03a209ac00505ea009409a8c290b4e16bc10b80f50332594c4518597088e061a09ac2f504de0092065c0950195019e033957a824b0f44920411d87da0c8a063c6bd165501be037959881471484367409584ba031c26280a30129032e290808101de03c406581b880cf001c192400585ea0094127811d026a0b3400283ff04ae17e406680670c6a0af4342954f024a0ffc1ed825705d6542c0ed872b132904d617a802503ba047619382f5004a093c39583ff04fa047409a877505e61d4caaa82ad061a155cb35923d238d04d617a802507fe093c39580cd026a04741c181ef04fa0b440b7822103b21da481181b112ca215433f854a8363165c0d841d983b20472110c2d10441076617a8025049e04d41ff872b070605bc2fc826f0f4a1dac9a18e57019a244208ec2f5004a260417a8025049e1cac13e811d05a204d413783ff0bf205bc3d281d882df176422396b121aa16bc2db8914823b17640b78453023a15642d78c2884fb0bd4012898104f90a6e20a8c2b129a2292149c4470a4212ca110c22110a909f617a80250bf209bcab941ef8bb2114c08e897d2b4e15620d8c58d15a105be06682e7042207bc0b7801c826b06c409a426f871a1a92127c24f04de0bd4253802484df093c17a80250da2085c2fc881f0b1a01c42a04135819a0ffc8f48135026206440b7c1b902dd09ae16082bd0cf20ee2130c4fd0ee1093e17a802513020bd401285f9049e1a943d2424f871a1e92115c04323d5084ea2788ee83bb03341ff82cd04ae0f6c31a80b305d61d420dec077023505be12e816e836314bc8c44171834a05f208ac6210c3a1d5207bc0870d3e0922067c50714810176059828e804b045407b802500ba03dc08a802516764e8452385c5032a0a2487b8ae910ca4fbc2ce910f0f3e2ce49d38b44804b00941ba8170804b033c07a842507ea0f541c6841f05b206f42e28195004a2bdc36f851721ee314c433830915d5009607a842507ea0f541c6841f05b206f40ca85c52d82009412981b1049d06f652a84eb1465033e2fc81bd0f4a164c5ab80cf0b1a2d620dec0f5149606f457680b30b262d5c3958213052506f60ca828880bb017459e417180ba2d5208ac115064d055e25f87d0822b055c0b885f7274204543cf95cf058a4c6c441858d03b905c608a80f702e206f405c8a59032a171405983d321ee164c4338b8f0f9e44442ec877f10be1c64149417180ba2e320abc1570de6045411582d904c205c453181950dc63cea130c33d02ae4e8499d86e7118e21140ab81150de608ac1eb83f505b2107c2ce839103e606bc51294f114ad08ae130822b0a0e2c12115c26b017a27cc2c6822b14bd09ae99d88c50ff60aac51a822b8a2e17140ca846c82af045407b8b950a26231c42288c122220cf42e1864515f202e40ab8a5883bb297c55d8b85032a555a0dec50715f105c605c833c8237046c7e094aa822b05c407b81dd084a4a1c20185f72a9217e40de8327069604e408a881e837b077421282e3000a084c0de85bf04d606542f190f70a2e21a44448195036e1b642c982af04fa1acc115426b8b2629d20eec42503ba163413541dd884a0b8c002821303ba16fc0ca826f2d7d0a4e2c68597052a2f6a109c5f70eea06dc3a28212837b0d2c44182d7037909f65648bd904f31a4c382426fa222164c3228b1284d7141c58a41dd8a0e28e20dec1bd071e090437b829d0479068e1c18747034506d62838b3082ef141c59a417181ee0774135817702e20f541fa838d083e0b640eb417182ee09ac2f183f507160f541c6841f05b21b9c99d88c3118a201c3fd81b505b205c42c68a40836b0fd41f785f5068627cc0c680bd025606d492883a31446088c51b426b82ee09869d0833c82ef0cf407a828301ea164c2cb8a7502ee29c2104c5dd22960b1c0c140cf8bea033c3bc84c3236507760ee8195041107760ca85c50dde0f541fa838d083e0b6419381950b8a0774b5f91110b8a0f4c2c987810d7e2cc20eec3d507ea0e3420f82d9032a06c42c68289166906c61c683d507ea0e2c20f82d92b2a1cac4f98861083106be2e28157832a43da07bc157035e06640ee80f7148e02e40d840f7835e055c0cc85c521ee219c3e7844301ee21bc3db81f516721c942c68b4081ef06bc0ab8b4507d2066407b8261148e02e41508ae884c3066434a42598bee1dd4128c52f2366130c3a281b70de21a0c2bc41978b1a2ec20bcc0c92b69055e19380f5035e055c0bc858d14a105e60cc80f50686) (ReplayFast.packedGroup 6 0x1458143b5800a2e921d7c00517550e9e0028bae873b00145c94397800a2eca1cac00516190dd60028b2886cb001458b435f800a2cba1adc00515c50d5e0028abc867b00145584337800a2aa2193c00515890c760028aca862b00145214311800a29e2185c00515310c1e0028a8285e3001447e42d5800a2a2a165c00514c10b160028a90857f001457342b9800a2b7a144c005145d0a0e0028ad884bb00145694253800a2db2128c00514a509160028b76847300145ad4227800a2fca10cc005182107be0028b7a83d3001459b41dd800a30120edc00513b907660028bf683af00145ce41c1800a2d920dac005164106c600281b114ca29b42f6932483630014536931f158629241a68a68835f0b5c11c41998dc6179c2e58314832f19442ad40238eee1de4011419583aa3fe20c3c40125d105de1d48ed282af00145868733166504ee0028b3315ea543c59b4135800a5784af14129a7220bfa091c00516064e2c5974113800a2c0c6338b2e81e700145c98bbb079a0b8418340cf8da618aa038c005158a2b9c28e8ad8804b1b64aaa40158d7e07ba002c005033200140ca807101e60c9c0128015042e0bac2c68a97148219142c988af151e443c184859080d70eb49a44025804a01ac2c6801507ea0f3419e80cf14a2145c9f285f513e60c742c98a492a9202f406281310076293c1f689050a7606e42ec845302ad033e035858d079a005419e825d0b864cec460911127161dfc3c087190d66048c067831d0226076a091d33b118a222405982d92d423b841c88ee52a0642d4b58850b0a4228ac53f86e104f101ae00a833d04ba29542c6806b14de153c54985d903ad044e2ec864e81e701c40798a4b042e0a0a079c071000a04d452c83cd002a29ec2f283270b86520446091110c8a4e2c3bf8a3914ea1c6405982950b2e061a038c337002a0cf405c80710b861d0c10b83bf0b1a2fc41888b1480e30cdc0798015064e17e43d280710246148421b4071802a1bcc2fc87a50dce0b2c01283ef064e1b9c57088c122224e2c00a86f30bf21e942f180b921b601c42b0858d038103ce19380b9002a07645ae40d18d7e093409d88c080e32c4c4868b5680d700549f28a96800b001400a80d100d60bac10b81130b1a0b12035c12901a216340798c6100e201ac2e2811316fa145c39140f380d6171408980f28253044c0688015042e065a079c2b9172101ae079811301a200540948a59185201ac2d9885507e60862094c0f30226170c00a82b914c5044e09485970b260f342e1832701e6034408981af0bca06c428b82890572461451d817714e106be2e1832701e600540d78a8482270f342e1832701e6034408985e50a2e0a2415c9185147e29d40bbc6b302ed06c61e685c3064e06be2908631066505de059883a822703cc00a965681e706bc0898015067a02c419b80d1012a03cc00285f900f21e943a1836502ee07a41b9837d156906be079800501a216342c982171751044e19b80f3000a005419e8113066e03cc0028593171d044e2c685971722044c5c541778162025403c874318de3d441b281e927fd03ce1298337079a06bc2f28015067a165c05880f302ee0ce41448b0e82ef005419e80b101a205dc0d840f3879a06bc2f281b501e507063228b14836b1acc2c98015067a034435f80b1162606c61ef844c835f0cdc28b80d1002a06bc10b8bf0835f005419e85e11ce602e458c41778d6603ca068c0d10bca00940bb85c503ba14d20bbc0d1036a06c40bb85170dbe0a242e18c531466167452440d1836a06c400a833d02ee009417a858d16f229540d7831d0212176429780d10e3215420dac337036300940e08227094a205c3e78535036a005440a910f0361089e0da8177004a04a452541c1836a05dc01280150b1a2d745bc8a550b8a26dcb4581370b261d34af48b74836b00542fc86f3086a163400a833d02ee2de40bd8177002a59520bbc6f5036a05dc01285c3002a0cf417a81c10bb2163434d81d787ea005454b81d7063a14bc9f783d705b2107c3b2855083830bd40048227038106d60bb80250b860f3400a81b507ce26dc15f41b5802a1a6c53d4177836a005419e858d02f602e40bb41b58b26005419e80b90369089e08681091525070637986e31d21044e0588521022506be00a82d514a901ae1448a34802b26040128327002a06bc0358199032a26042c98a7504b20a0a035c06b0253091429a406b84a60c9c00a81af08060944066809509ea145c1e685e30512164c8c28a3914ea1acc059856b059a095c09486b10dd60a3c15e830b00ea4a94aef81c1003a089c03582f084a306bc00a85f7064e1dd42c98a750b1a094453b430b814e13d40598179025e066c158845305e656b4027828e84a70de42e187da802b00540cc83270162005417a85c30b2617dc1f18c29250e02e41298c6f24760f9c02884330616207435985e3108a16e4276401585ea0c9c05885dd06ae17cc3a2801518524a1c90781b7017231bc098809b238208542788377256d00563a285f30eea14bc8d985790986131431c801500561a0cb1d8e5886af0c9c0d785f907c6207a19cc5210265044e20884c52b3e111c089808108ce00aa0d7c981035d0b1609a8289160106be0128395274216340d7879f058a29449f780ce835f14d43e78867035d0cde9d08326863b))))) (q (q (q (ReplayFast.packedGroup 6 0x48cc3b880d701b61dac9fe8054816f01c401f8009263e27e4379947b1c7247443d1923301b60a6c0ef81f91dad01c6a3d80c91c72029498f85f1021a1e848eb874113c250c443e809b0d0207ec30f83350da24c6c10581cb0d42115436880b72aee4c6c0de803f001225f40448071053636c45678aa1144e2b341108ab680e300fc17984171b5e01c43eb833f13922b3c5508a2727722b32086c6d5263e1bcca3d80bd007e0fd405280730f4623c443e93ef021a04a40d881ff1636161c59241ff8dc217a424d41b18dc21b4c35e90ea82531b4c04f86e3218a06c483080d901ba07fc70690d30252120c5fc41ff88c22a120d8c461164504a604c906101aa3902086c6d30de6079425690ea814b0434478810d007e4c7c094887d27de02940d88a4f16d22bc42e883d30a22130404c84d5107a1f540ba81090da22cfa0d8c10d025221f49f786d3263e02940ff810d02524fbc43e803f263e162436881b1045e27e45288af327722d02117ca5515ee4ee45a241b196de27e45b541298f4604360d8810d263e04a45ba8b572b6e23048888ac329462da2094c5f10252148c36b4129845e08340d88129263e098c5bc858f16cd098e106931f2b6e230488882630b1e528c5af4263a9462daa117c20d02524c7c5ac858f16a506c651081b0841b17c4213420b8f3a4c720d8c129021a4c7c5b8858f04c504a64fc810d27ca4c7c0948b57168e2d7493285610a46292c1cd8b548253043498f93e5158604a45a58b5124ca15842f5820d036104a6561931f06e604a41058b7516de174c297856114aa064c0fa85cf050e205a094d26524862dd452786df0bd60f140c98716821b09dc08681290b12099c98f93e52d1608bc1b9834714aa082e2f58385041508beb45822f149109de08685890252099c9f2931f26ba0b8c13b837306f22ce213bd68b04ee2d44b118aea84ef153c5a2962315d1099e98f8b79085e099c528935d15e6588c1b98379169a02345a04267859e2512094c589263e0cd44fc859516c5043698f810d27ca099a086d31f021a182c292859516a504363ce810d263e0b1c09482678b122d62094d31f15862d545ae82e30252292a086d31f167604345a3836f04f9098e98f85f10f3a0cd498e8b60845f25141a387cd06e6443cadb8b50841756dc46088c922221edc105820dab6e230488894a311921edc1e3820d03260c02106d3e5263e07d45a4420ba9464c7c1f4820d149a4d741718aef04162cf2106d4a327ca0f1c900822f041a0b8c1b98a68845f0f1c1bc9200841b4f941b98b8084170de41174209832653f20fbc445078e0c020e6c6d30f4a11947c241c9ad760d4a0d5c3150be2024451c81a5264a1e8c51f86070b12153c2d48a4127ea28da0d2c1a51472024604888c12222528c51e8ac30629024604895b71489069651a831503071e8c3684091862a02444fc88f11482162451f40919472100c3ba83150be24c7c0c7818d2a9228cc3ce863b0e2a1f8c51b80ff01220dcc0bec43f077e0ef20a9d1cf0fb104e61e88781225a1724162412788920eba08ec03f0511031e16980c681a70f3c3fa8270818f0b6c19e82d90006111435f803f04a2031c1fa912d115e22dc887888901a604740f7846d274e4d7c8a6870108860e7c3978273268e06140fb820d0152423208ec4250005034e21286f2818f0e3400140c3942250047a440a98c3a5632052c6bf0d7a2bba04fc6bf018d00fe052801707ea17d40c681312a9227cc0e683d905c610640e48003013e00fc0c140a584ce02a41ec83f5002e17d40c680a502fa04c44f980bd04124f940e6821708320b640f9804f0aaa09dc6d882bf0506047419340a987ea005c2fa818d026227cc04f8418807f16a4061891d002e08241fa85f5031a0c7c9f281cd07b211943698391071a1da4b16803f024e0d5c193854f0571027e0218041256901c610580711b4a053c6c0407182a60564747401787b2005c19d81a50306169cab580dd2691005e038801724e101c620983a12742073400b956b241e169c8a580f9289e55fc09c8075013e038c48e80c307221da41c686c508ca1b4c093835b00e20cda04fc0ef05a61bcc23684650da6217200bd3a10826027c05483a1039a033406480d501ae06ac0698419123a030c00b82630c3e11743b493e3085612fe1fc85890859104e1fa83d902fa060c2d3956b13b606320d2c3f5039a0f64139833b02fa060c2d3956b031a031401381a50086000c078433b87b202a404f84130675005e1fa83d9097e55ac0c680ff002e0ef42d6914a897f0fd41ec85a70b661f7c8a544b385c20424af7441d8a220f2a207c4650da64152118c44b081e20543fb8803083a0d1c21e825104620a2220ec41d0572102c118c1d5046105b6344816c895f075421944a78d7a094a252c3c726f511c627c8f668563148c1584005800a1e12236c0052bc111ae0028658800700140014467800a5482232c00529a1114e00295d888a30014a8b444d800a21da225c005298111160028af4888700145a7443d800a29b221dc005170d10de0028bca886b00145e24433800a2eea218c00517a910b60028bfc88470014604441d800a2f3a20ac00517d5102e0028b728803001460b43fd800a2cca1fcc00518010fce0028a9487e300145f743e1800a30621e5c00517c90f260028bdc8783) (ReplayFast.packedGroup 6 0x174436f82bf03d2089c0c9837d09510106006804107ea00fc1c58129018e043428a86bf024a45442cd9485061504a61ea889c821b145406382d9066e07a413c88bd2675010600687a500821bcc09480f502fe04340f48365035617ac0c981f6821b060c0868310830704340c0ca5d061505fe07a86f301a21e9428a90db05ae03947c58e1302fe01f418e417f832601f414441298a4e0602020c7a5001a060c0bf80cd0582465486583ff058630a442a82170b4e01bc231804101de039c709852709c611f485c4041a32a018c02081e7044a084a020c08925920104094417f83061e9400682d11852215410b85a725f6432c2438e1301be364c0bf812883333764828848920bd060e8af915d019a0ffc0178183059a095c893912911525184374418390aa30a42ba85b10b4e45743d2800d22ce060c03481990f960224023804109e2149c28a898e8333085c8af915d019a0ffc3d282d10332067c15e9305044a09820cfc3b90d020e3c3b84199845209aa0c1c855185215d406687a5001a060c16880ef01ce149c27187d8830721546148575019a1e9400687cb033e3a6c773850b0a4e138c07a80e7056607841449151066d060628a90da82fb1b7c18541299f16432c76b8e4502d603fe23083f281a31e9483340c188ca1b4c293851521b102462d49224811b5a7c24984872079015eb0a8487093a412a006c00d011a175402b852326c902360068055011a2f5c0068055011a015c90780bd014a17c40e4820b13f229c45ec819917b5023600680570c7602340068057241e02f405285f10392082c3ce89f914ce2f0443e8bc303322efa046c00d014a015c94385f1080655243ba931f06e61e743cc94310e2a1abc07f817c80af0304046800d014a0f9c1e3951d012203041e3808d001a0294370805707ce17c41b9837916fe2c1c35f821b0e06142c36b8bc10b925a643c080d1115e0b8c887950f178502460608057001a02941f3935d01220da4068837306fa0de45338b7f15820f1416b840d09a6205a048c00d26ba030405283e701220f1c20488172222528c5618a7c812303040c980c1078a43fc046c057001a029406083e70be22f1c046935d150a0dcc0c983470ce22ffc35e86d70a462fe2046c08d150a2c8c02b8bc70182174400b408d811a00340528b23049a015c5e380c107ce03d45cf86bf06d502365918057178e03045fc85cd002d015e00680a501820f9c98f83fb248e077c05e809100ae2c8c92887fb10360f0c1f3840d0af6064c1bc8a85011a2e7a02bc0c1001a4c7c0ef809126ba015c5424091805e00341fd9247017a0294adb85eb118a232419093e10ff61edc12583991dda48040948193012104a69f2935d00f22c742c48b1e8123024415a837914b503060068055014a2f7c1f7812907f6491c05e80c115860032094c00d014a01545ef83ef025103461b9819314cd03061918bd6817f179c4744057801a09cc2f883fb031a04bc92380c5033602942e883c507ce064c39b91bf0f8255d440b86b30d7a1c643e78f912ab2041402b82e707b6167a02bcb9705622e62006c02f001a07041ff80cd00ae06d41668257057a074c17c83c909420c1c2e880bf03ba13d409580c1086a44a40e881d68183064c0fa88f5102e431c0eb40bf84ae0b3401780bf086a07d40c98739102e53d40eb83f709a502fe89482ef03ae1ce41834057801a07041e88057086a31841fc80bf079200fc4c0830715ae174489681d71172162408487b5085a05d404c830903b102fe00681c1130207741f4800d0382015c21a962306fa097c12e405781820f241f283d1017e07641b98017081206042e48815060e10b488783e300ad030600681c1007e260418393ad03b902fe1e8800d038248a4457910f1302015e9d381dc802f1afc1e883e5017d003600b843507d60034183803f079203040da824d0d7e0dac0eb80f500ae0762060c00d060e00fc1e483c7002e10d41f59311017216f40ec86bd017f0dcc9bd400d802e10d41e9800d030607742f5933b229e23040ec87ff222244b4a1281b50d665a840d680d10966075a006c3d302c6005c21a83eb079200340da824d030244b445787f71572202c0ee83310bee5414a33400d8792005c21a83730792005c21a83d307d6102440a88030fee17449bd86b3102e0d340ec80b30dc609940ed89b70326075c491825d03aa0a9415580bf01820e8c006822281a30fd41c583d5084a0e3412e841f03ba255c16c81b4802f0fec0688343002e0c1c0d883c9071655dc2ce825d03ba255c0da41b18ba20f9c0c991bf2d32205c18c81b4802f08b400b80f5022e06d41e481d927a20772068c0d1060e4f9403c84be81a3075c06883c907ce1cda068c5d102c655dc2ce81dd036a0fbc068933a8307483c05e803f060e10d41f587d313fe06d2094cac3014a015409485eb03062f5c35e84aa8307029402a8129267623243db8183177e0f1c0d4c3730811060e1a680a482532f7c1a68bf8821b14548a840b79efe01c60ad8e0c80ab1b540388385080a060c03888f128f603140d4803f001202dc715923301ae036c02a93030466159a05bc071007e23c400486d3263e51ec06281a927ca032405b8455258249ec023861d23221e8c98d923301ba36c43eb89cf1542165455240b780e251ec06281a9007e002405b87a32636)) (q (ReplayFast.packedGroup 6 0x38f47db84cd0b0500e60a082651b9237940a78d8301f2048400480ab038a35ac6dd84cd299500ce00c82cd0de600e401980590a4a003202cc14108ea04348e7805902ba379202cc15908fa41f201cc2cd0de6006401c815b1c0500e616686f3005a0374292818b001a04343b481528067380c0ac908480330b34379802d1eb6006404e80331ee6039403c40339e9a0b5c16682650072369c24780331e52446c9da807506aa0d648d08f6704ea3d2402d942d1e3100ce019826500b2081403f942d0f7a3c648be827f050238942208f7e813b00b416686f31eb6099404e8f73028e00e606f80d90071051e16686f3005a02747ad8f731b4e123c08ac60b0ed212f4006409d8de63d6c0728da70a4a022e249800c803300b416686f31eb6099476e808b1e9a006406e8cca8117051c6d380e501be03647b980399c4a394401c84cd011602743e2882722a63de4731847080330b34379802d1eb63dcc76e860b01224e2436b80a101be1d943af857d1c4a3e1c00c84cd0a7a59da050cda702923b7203ccf4d02be369a029c15d028a3bd2016c5f1005a038c06e85230a4a491c0c5924908e60ecc0c883fb055a44c42e9897d007714bc6da402d8be24d7402986d70c0a00b4028876109ca332c0cc818c805b00ec30587650ebe1da41668fd50de617c436b8ac300a60b5c132807907b6019431f832b08ea0ec4174818d248e10649da80d9005a522c22786cd0d4602840c08aa68143028400c811502aa3a4474586fd1d1904566d18d951b52190c4318669033a0452050c15101410456384849e8143056c6bf8d871ae2190c8d6886280f317c401d860b0eca1da41668fd50de61b5c561805326ba0b5c16c839307f60634923834f069204bc06c8419014201e40bf81810fae056c6c08d7d0df6360a050c65b089e05fc0c087d702b635fc6c28d7d092e564a01dcac300a617c436b81150cb600ec05080c50322491a08ac71108ba01442b3403b80760454121403b8076045602880470acd00ee32f86550cb6014c7ea876f022a00ec2738ccb033303540c840538cc6014c41641918752541a0c2ca890b122a1a0c1c79b0ebe1e620c0c15102b635cc6bf82031ae105fe0b387ad0fae3a4437d8e8a827f223409f4031806209d20b2c31d03260a2209fc2af02aa04fc6c441358d7a12c2093d2b90ab5043624884931c11030636f86e316b901e6142858480d716ac7e3402980524ed201bc06b080617dca8d8775011a195435080372956483c062852700f20014aef84df09b2139c48a407989c2065a035d1a309ea220403b87c929550016020874705fa05e4201800500d6000c944818480d70104a4a80050ec61da420185f72a361594006851502f20bf43e486d90e8e030496781650de21abc03c829d021a01ac8248527016601743128ccf221504360df84a3090101e628a82fd0db21a34382888f0f6e221c88894950ec61da4086846100d60fc412283fd022e01e41e383e724020bdc093410da09240b4039815f1ba1030620185f72a360bf430f8c290de100160068515008205e417e87c9000a0e0c00180a8800b01042b2800d0a2a05e417e87c90e8e100c0548003041e0bcc0c2834b238a1e9ca198005090e127435f90c08153015c0399049090a414a039c0db241d01be02784a280d7145407f84610ba245441f881d107fa01941d34041801a010403180ad0a2a03340018855185216c42d382eb07ea0434293809500de09cc097819b0372039c02384f10d5602a4376806b043901be03183f5015a085c03988550082000c006897d01821b6410e821f00de0eb49df8391104a022402b40c1801a018c05685151852177c10b82eb007e03043468705110a221c8879111026a0c2c8a881e8826b1e343c383ed02ae44b421e410d819a00fc00188550092085c17582e51e6a103c182817f01dd030603180ad10aa00340208003019a0fd410b8073026a01a401f8049185216c42d382eb021a030479a840f060a05fe754897d01120e440a7902e8183000c06683f5042e01cc09a803f10aa012461485b10b4e0bac29380e1012a05fc27886ab01521bb4060417f81c200fc07f80690006502c0238f1528aa066c0bf8e57018105fe0c1817f139e06047584183803206cc0c0c15703d105fe1c8814f009504d6077864701ce138c293410d8006413c7998ea7209245742939167021a03842718646821b38d4278816b1e2a19cc0d540ad80c60fd40208003001a11b437980ad021a413c82e807313e6127424b8dd701b6415a086c6f308da000c060c48520b902b6056846d0082000c3b486f31e76057481a40ad8de611b4020800320cd018e02080030f4a018c09a40a7865a466c93380a7001e0642031c7a50082000c1ff80cd02fe45748af80ad04ae0af44549195001a018c02e85270a2a4162031c063199e0662056c04100061e940c1817f001a03040c0809522ba459c06687a5000630a442a810d04e6186c0cd80ad01ce1a2c0419454821b174409294890219060e06683ff001a085c25086db0312030463780b10e1505fe3d28041000600342b5821d01820eb43a18003043e15ac3d2817f20cd06061888181035504361e0873906c9010600680410db211b42b5826f0f4a030407a817d02fe0434168821e82ff11b40be85d1021a079c36f812583d2089c00b8430821b) (q (ReplayFast.packedGroup 6 0x24bc1e588b9012e1ed4029946f0829014e4c08339008100fe38087030d1a14540069591037a0a4a01ec3390009001e0e883b4800300f4003805b000244b445b87f300a5000601e805b065e001c35f8265008200fc1fa830b02fa000406382510252033442a82cb025e135c065811d0d8a033a000c5eb0d7e0f4423a824d07de4cec127821b11822314043870122f21fec08e88eb054619ec000405b807a019401e803f042e09bc02d830b05960fcc4a4843c80b700f413780cd042e0b4c0038041225a016c4578397275210ea02dc6bf07a2099489688af116e443c3f9804900b64e9c10c85210d7203bcb17836d057d016e218843726be1ae41cf867b064d01262e880990269001e01e803f07ea001c0638129009201941758c29042e21540f4839503560ff41e085df02561b7c0ab82e102c60f4c408936d0496074c502404987ea00f40638129008200fc2ce844503560f040668855009204bc1c384d70196042419b84650da60dec75a4007807a010401f83f5052e01949f2859d027606ac2e8805b11820f4c23291110a421dfc38c83870666048c1ea838b05ce4e04ad7832529aa0484003861f01f5016e09d96c5035500f603a803d0bee1e7cae793ef00b60cda01ec79f084a000c03381fd07ea17dcaa49287130200fc9f781cf28c600f402d874507820e540d5810923763a82033c5f72b9e260402d89ff0889016e4c0803f00ce094402d842500d601d63cf931a80d71afc063833d0f3e0582033d20f017a109437180030d7e0f4401f87b10a161454006806707d610f421d912d021e22dc19387f3010e48449ce40678d7e0f4412687d30a3e0b2c3fc91112c0e07b2032c3f508da019c0b183d300d61afc89688af221e019499d844d049a10c49d29323057e0e2c1cb406b80ce0f4c1fa806b018e111422180650252230410387ff222212cc17f9425035a094c35996a080d71bcc23683f500d607a400c83d7083e0e440f9846b1ff501ae03383d300820fd42f5933b229e230446291110ff65094359806b07160b6c1c8869f010e107c124824707ae3c5431e83750a4212da035c44d0de611b402083f503e601e4035839500ea10da03cc337050601d600c80b300ba1484094895e80d70fd40ea8ffb05460a9400c83a3017a27cc0c4815702561e3a033c6f308da010401f83f50616094421e85eb2676230c46288070ff6019c0d5801907ae04a420f82cb07220b841448223028a3cea033c3d10d7e23dc12780870239019622193a703dd016e212805a80c71afc37182a5274623aa02dd20f017a260421d845f040d014e9f283f50d7e0f4c89688af221e014c1ea837f220a0b9c03380c70e564cec200858907c1014e001912d11721ed445b87f3115e443c02086bf07ea17441e983872692016c1d5935f26761b7c8a6839f0e5e0d840978053040e032c39483b480a719ec03184d7010e014c084817480c70cf406581090d860a0a02dc00326920eb41c380410d7e09941fa839700b607bc06684d7140a087436282bf03e24664315405ba25a22dc3f988eb021e06b407b82be80a7025c04c80f10a42094a028cef10292377a013c0270932125c23f8df68073279c3d2403388a208c439582950063145400640278f4e127424390ba80330b3416c8019004e00c4236950c806300e4013801900060f6c16b82cd0ea6483c20180bd018a0324018817100660cf414491bf07ce1b8c2e888150f821fdc35994c3054d00ce90780c9250e083c0194039804e006400182d7059a0b6411c831d0dc654349078403041e4a1c06280c9006200ce061942902cd009e013920f0032000c1ed80c908064a1c166803328621c5417494dc80670b34013801900060b5c2fb82d9241e032420180c500620f6c3a9817102ca068c441820f05e600cc37b829d0ed21d8cb2640338302128c0288029897a10ac00640278066006416c82cd08da1bcc3d28d6300060f6c16b826501ea551c98880af09020444171822d0836169c01384b508a200a4a96957f2126409c0748e1321960c6c18b852721de3fac23a864d04021c4a019c2d905ae00640b287a5059a1bcc236800300c600b411c8311044e17ac99d83d3229e23041e5911101661484456871900ca1d6c3838432805b0df40c983c7271e0c2a00cc0190dc6029200cc0190f3a0bcc30540198be20b34379802d003200cc01c90a901ca014a01cc03300320b34379802d0072014e0ad8df08073142c01982cd0de600b4029800d007211fc84e405381b2037c0198019059a1bcc016806b0d9205440a280811d7e03e477d40399cc6125c857403380320b34379935d05ae00cc072803900b6014c006848d08ee01d48458e6320f901d60a7814300ea364c7668e631d8901d67828e631df9014e9ae82cd0de600640198039084e02140a8807523d6014a03ac15d1d6d016e842814f02863b2477f80f90086364c2138120807300cc0728019059a1bcc9ae803902a2051436b8ec904563bfa01cc03900b3122c00640398066036406f80e500320b34379802d26ba0b6421380850c1601ac9c48769199602d47ed868900720d040c981848073132c2668e408067006416686f3005a00cc28580390916045201cc48b0282142c016935d05ae0b3400684270072446c03a91a1096d00e60a08039029a056475b900b01f2048400480ab038a) (ReplayFast.packedGroup 6 0x1accb0b88bb0f6e10243e08373032610f2003c023001600cc0039465006e220c22580190002009404b803906d2114411e94f6807351941e3840926f6205c35e87cf05aa064cb30402587b6008c01b88830066112c1e3800b00320004491829108a2092c9bd8409094e1af440a843705061fdca6d81d5004a0a8a01bc0330016008c01b80390696001a01cc17900324a1c24083df015e04bc30c4007a8ca00e40c9805b0d7a001a022c06f090100e61e3946504a20b5416583e70d7a0de49bd4037801600e417e40338016008c00083cb0d7a00cc3448037008a4a6417e4045880610cc022827b0cba156ca55872f0e8a0fc41648311284a22bc401804b038a1d3a025c239038e0e72022c8830bee100c00c8045024e060c37b8240808b220c21983cb04720c740ea8e31008a156c0cb865b1b623fc403984cd027901162fb840303061bdc49b4037800200da01cc68900464a62019c001006600de0578311012e002c1e585cd026900ce000800b07961af4011823900320a3c0198001004608e43718001073a0f3400c828f035a002c1e585cd0d7a00dc219836f01e61c7c20a95bb062212cc40088b505fd00de000800b079657ac457883f0002483c9f280bd017e0fc2019c92301760c742198883032900b6290863680170004011800b047200643718035003202cc01980c5017a002c00080b906220f4c2e8802308064a1c01c86b300ba00dc01684e72bbe1d5c02784670726012a01cc001004608e43718781222622bc28585150fee03c41e482a5010e021418e819b095d00b694380c901720c4411c80b3003200dc219888312fa00b478f84a303aa3a1418e810912460e7201bc01900ba031405c83110176066c097839d2bbe0114027821502120c741e4807d1ae900b600c80b302360fc494380b9062225f4251802d08c20f2429090b5088e207a016ce3502d63a9a005c00b032600b201ac6f301a100b600c80b30066031405e802301720f1c128803501e200dc0428087005a0a24943812b03360dc421e4037806a02e400c80b30046094401980c5017a0f1c00680ad06ee14542019287209204ac07f813709ce10f40d78371051100d605c802304a20064371850b0a4200340568377006e00e416280350cf202a201cc0190166008c29080ad0806003428580b904a21b8c01980c5078e17242c3911307e61acc03284e7087a1d5cb0e82ca806703b490785210081002e00580b900660b2c1ed802304a246fc40a87f707ce006405982f1078e000487f86e3061600dc31286650c4e1a1433c86810d0650c401c843d00a60e3c3b2828903aa3fdc7fe8fff1fe60a8c348870904aa158c2344053a9b653dc14440378bee100c0c182fd206a0dcc21e40338172008c005825100320f1c1bc90ff0dc60c2c2fb84030066060c81a4033801602e400c8577058a008c12883c721fe0c2c019843d0dc646fc40a8803107e00d4341825907e604b447a810305120c0c00680ff054233dc14c9322806b008c951840301660064000929900a6047c00680a70a1601cc01b80a8806717dc011800105fa0464019929900a60012019c72502f2046c00082fd0cf20a4c002400b804600cc006800b006a01960008004806b17441e3844b136e1034aba843b102e1c641b987cf068e55641d781050bb244542c783a68017006401180b300b61acc02e86bb0d6a00cc2e88163078e1324132800105ea0f6c49182910496096c032844b08a21034aba83472d02205440b880b03421f3c269870d2ab200d4390800b015a1994378955480cb02ec020405b8ba20f1c3c089d3009222ec08287b7237e07d4a478443067a0e044d34033803202cc05c8023000200ca024c5d1078e1e044e988bb02121edc8df82068067148407680f1018a021c0428f351e821e9420192870946139c095819b037a1144799804b09ee00cc1c9402380460f1c024898100b607a41f495b711921edc03281a9072901960f48065041206aa02dc98100460ffc06680190ad6128412b915d22be28141a286851276016c1349129005a174410481d1072d00b61e3830b051200b487f405b878e016c185843d06e64e3a02dc2570032174402d84310e7256dc0c9843b118210a4269405b88a6016c04b81930a11016e00c8633051d008e024800113020ffc066822706ca006425082570622008c2198041274e230488882ff079602cc05180eb254d008e000804906ca0334134831d18c20fc42b583ff0032095c502868509420c442e889810f4a01048ae915f2332008c894839d06f61624084841500a60f2c35e813521223b5404b8235051d014e0598521023d01260008981019a085c42a804100a6089c1f8805b086601941888049079602540b7819a80b7000428e93a712920f2c460839d222203d4896831080a730a42d8898100820994029805b0616019c000898100ca0492033c5c90b9a100410c80b10821019606681a700061b6a02dc98100021e941f486bf07a256dc36f96231182086c380836922221a34b0f91fe80a7064c35f83d11302014c02d85d1225a274c4679699116e04141b4839f07d21fcc13681ad05f60e5c08583290e56100202dc05304ca016c4c091b90615014e132805b0002014c188405b800226041ff80cd031230a40e685b1008231bc07a80b1082205bc91d40538d7e0994000892b225a)))) (q (q (ReplayFast.packedGroup 6 0x369c0468f67239e01d47bc4071804601c2052c003016e148c1798055005a030437980e50032029205bc0a700aa00b406086f300b6018c00185f1016e021c06140b7814e015401680c10de6000c00c8ac3014b1b4c05280b681874e2400c86d3014a001402090d2814f3f540014023804606aa052c05500320052051c0a30c02029c05240bf812e01e486040bda08e414403f8dd88177023403c8dce813b027404dc097013502e61d492b2816b382c04b8df28167367c03c8d9c811f023c26d84c68163011c22c861d08b502960528f56815f1f1c33a80ee800b01540028be707ce02bc0588a8c800b0014057c0030be20c4c02ec0030bae17c407180dd0dc9001602a829700b600640578b1114e60f3c0b1824d0dc217448968005115e2edc1c483fb00b902be00185f1015d02c62e881930f8102be37080190d0e0fbc10d87030a16000c30285bd0f82057425240ad9b36052476c40a987660aa40bb40a7812e01bc7aa40a580b23dba051cf61012e3df2050c5d32be900d62d58034813b410403c904a8137022481e409980de0164820400d892a003204bc491001902562c7800c81271224006408d890e0032044c4850019020623f800c80ff11f4006407d88f6003203cc479001901d624e800c80df125c006406b87b6183a033c3bb020d006e00d80a080cb02ac0d7405580aa000a031c0a5000501761f782de80af175c7e2804322490146006808d1c56015a01ec03d00a1016e00c82dc80a71654006400ba46e002c91b86fd0dfe4182025cfd92a590126ad8813e808b1374263809301cd006e0ad81451b21004e009801b011100f60af803c80831464006403f9c063dcc0a68ec8807b052c6c7401d8b6a14cc364801c807304240858afe804f12ec013800c806f0a6c00640358b62181a016d31f000500ae203845a804b06cc0ae959680471b041b340178012159a005d05b0df64172000c7a30001001e0038eef02923772003c14b02be3632002c6bf09e61e02001c0050002001c1b286bf07a2008c11c8003241e089c00580410bd600e416e40038002008c00282390dc6001c1b280bd00060fc400b85e70936089a001c0010046001411c800706ca000c17193e50622117c2194017a50e032406280050002000c0038017062203d41ee83cb02e2144406a80d7081d005e002800107e2179c064811b017a008c11c800706ca140c1e580c5017a0004011800504721b8c00383650d7e1ec489687d30a16145445788b707d60f243fb87f3111210cc031870103360c7434680830db9001601683e7000a00ac0028007002e08240f44017800e0014016801706be064cb468944802f009490780bd000e0014016834d06ea1b8c1fe85d107ce064c8df9575102a205c38c883f0f9e0a840b98439036900160028025078e005c1f9843d006a0c2c1b98542806b005c01b82d5000e000c01683e7000a00d435f83c7241e02f4371851f0f621fe4285851522f24444006939d0272025c0994037869a00b200bc00301ea4cac00b85c90b9a108a00bc003000e00b41f38005006a005c1a68436806b0f1c17a81a5072a03d4232837506e614fa002c00305ea001c0118001000a069407a811708ca1b4c01a4005806e1afc01683e7078e0bf436c80050f021404457400580020bf40bc8003022e008c00385c928ca0b1410881b901360adc2908004806f00dc2de859b0d7e00b41e38003000e008c00082730016010423182dd061600e6043824e806f00043d286bf005a0f9c1e38023000e5a649bd8159000a002c23686f305ba021c709402d8006001c0118001088a1afc016825101ea1b4c12985cd002e110c08b80358f4a11b42b4402d8046001c222802b0046001c222912d11721ed445b87f30d7e0f1c000839f089609c404b809904a6251401e840a804b000c01182e3004a00b4128802b0686112a016c0250d7e000c17183c707ce00ac9f2843d002e0dcc2e494650af60b1440a881710362ae48888889061647fc37192870e3200fa015c5d103265a62012c00305ea001c17181a50ba2008c22283e7032646fc3e0881708ca1f3caac946f020a05a41af40038002008c0038003004a00b4222836507820f9c1bc8737022606ac1d2817b018a032423286d3005600d4756402d8002009401183d10d7e00b411c839d049a00dc1888163284a22bc99193e5086500de000802d073a0094001800727ca10cc2a784150ac205ec20e840e805b1afc012802300924f94016843b002e17242e683af02f60ed2016d3e508960f441bc804526f6319c2e6840b02f6094a012c0390d7e0f4401b80030002008c012804904720e74188824d02c61744a128109021e22bc069831d2646025c01680050865012635f804904a20b2c1bc80448093064c024404587ce09340f1857a804b00e401b8025000631bc0589287241e128c05e804312fa03c417682fc807300dc01280010046001c222836507820f9c01c83e306f2044a01cc3c106ca08dc0d540258006009201bc0030002001c23286d3006e1e948324037800e119436980031e7200d475684a30086056c6ea40358006054479c403387b600643ab81c5076e0a2a003c007003200960118001001711b401a4007801600643ba8403006e001c94382c907be02bc022813105c619b430b81b6800f002ca328033004600dc22583c7000e) (ReplayFast.packedGroup 6 0x2fc0008455002a008c0c98086803b004c02480b7001a000405f8455003a159c00fc7690109007602e8013801a004c00e800d016e02fc0008455000a1da4038801f02ba018200fc15d1e65007600e8005016e02fc0008455017a419c82880db09fe39c200ec00d002700cc0028e632346039a006c0b7005a46540068013017e000422a8033000a416c71b9041006e00747fb84d10d06036c00f905d00560a7c0298b68805b02dc05f800108aa001404e400d817e1a2401b80b7017e000422a8019002e004c00690e4802702dc05f800108aa001400980170d1200e200cc0bf0ab5004e00980b7000a012404d4013816e001400986f9012e4112009c0b7003202c401f4001800a00b48ae80010026009430e80b700a24394871823b006e003600690c301b613fc73b4051800a00b48ae80010026009430e80b720ca08ec01cc0370185009682f86f920cd004e0168033000a1a34365801300aa017a009c651000200148324001805a187401980bf016e001400b803700a2027434686570d961a743b4800100be00c40098057004a55e40d595a100723b0c03c8ebc80bf02fc28580150182027a016c02d022d014602f8050805b00b495c40658232457202ec02d00e61bca024c033016e0342021c043011a0322021cdd10112374a01bc033016e033a019c0b701c2010c01980f501ba0194b4a8084806700cc06f80f301b2010c07080b7006e02148d291cf009100de06f804301c202dc06280b4801b00dc86190a3001a37f2019c0e1016e019403380e50ed200cc8e7805c8067038402180b7006501a601686f280cf0194033804301c202dc08380870ed2473c03d406780ca010c07080b72d2a021a032c04301c202dc002801c80bb05740564037806e01f40498df2809701740724043a4da02dc05f92c1000a11bc30f808f0c3a0384021404581ea0414297805c808703cc0228cfd1ba60234021904a808b03cc03a8c3501123744021d19b06ba01dc07a857324dd00ee37c904b011a374a01bce0b00fe42c2010d44f00860fec097828c803b031c820808b1ba5005e07595c30152007400b8769006e4c2c03186e30037006c7bc80751b4d006e0a88ecd00ea360a00bd30900ca001406e801d008a017400d8021002e14dc05485670a9200ce00280ba802f019400e801b004202a4369803b1f6600dc3b4876302da159c08180050242005c05581c300d5007600280650036008406e86d30206038406d8069009600ecabc8067003a020c019806f031d019e03280db000a038406f80dd0da6017403386a90d9a03dc335402181ba008408093dd00b9006e03280dd0036036c0c5401b81d6570c06980eb0036025401681e481a702a401d857f1f661d7401b40a98da6040c344845b24ce466c01d807700910196002868908420192037c3a901510196037806500b101be026913080cb1b4c328816d00ca116403780d281ab38ac22a805f08ae1874a24802680df1da40ae80d480b30164037812280b3049404080592131049609290a4824f41bc04b9080824b01e485d41238112025c84b403b81ea03cc01d40d58246020406a4123a0de01e483b411f823e020402c903c823f412403c903e8163025c058401f9cde025c7364003803e000a02ec05d000504767eb80028147028c00140a18142000a02bc0570005012e0258002806b00d4001411b8c1a000a08cca210005045e1a88002812302440014115841a000a089cac30005044631d8002821f1984001410d8e62000a085d2fd000504269238002820f4c840014105a75e000a081d35d000503fe7e2800281f7490c00140f7a492000a07ac5ed000503ce2e9800281e317bc00140ed8be2000a075c79d000503a6305800281cb181c00140e38c0a000a06fc601000503762ff800281b3175c00140d78baa000a06ac05920d9034e0698f6300f23d52069c08100b23d4a063c075012e373a022c6a9008902c60018523000a20c405890430df2411203dc07b018d00de25c8036815b02b403d8bb481a31a0c067d19b000a01b418640bb819e02ec81e40cf8176022c6e840cd800a19f421040cbacb2013600280470099032603a904a818f36240a580ac809f08fc123804f27a501ee0ad807b02be02b2062c075011642c2005d15d0015013602680f08187414403e9046818356dc36f915480c3023404480791b323cdc8cb8f30803f19e435087cb225e018400f40bf8a46000a05bc525000502ce00280f0803302fc00c808921350296823807920a1021e059808b011a3d4a042c085011a022c85140859bfa01e46f94071a05601e4816405d8c020d8a00fc01f030e4ae202dc08523d50106020808900ea37e2020ce07011a430201fc03f1bde025c703403f811601d48564031806237e403c8dee8063022c046909a803302fc8564005800601747ea805d000600fc052803100e200b4379806300aa016c5619243078e43fc00c86d30326008c002815b0082021c706403f814a01c401686f300ba000c00c8f7303262b0c92186d30046434a018c071005a1bcc02e8003007e00c42f8801927121b4c04f90d2807f01c401686f300ba015402d80630006006410680870d3e00a4561924300361d8404f80050a2200fa038c6e300c5017603186e3000603742918525199600b417986f300ba03940528019016e064c3698070816f)) (q (ReplayFast.packedGroup 4 0xc00080bf016e00140069197008e502c22c800f00ca004a007c001000602fc0069197000a502c05b80dd005e003cb00815d02a2051400a904d01123b2c7818011211100560078003001a02fc8cb8005002a463c8254015816e000c006940b017e465c002800f01120004b00814502a2057401780dd20623aac77480118a9a1c9c010400f801a02dc05f8003008e11640328000801b02dc002809d001a000c3b480dd01b600040198005021201741fd80630eba133c726810f02ba054439a86e31d6d003605b80050149000e01980b7000a039c00180bb000200cc05f80b7000a00dc18786270c220112001c0b7000a000c30e8655006e010a001c005000202fc05b879308b20044007800303760032009c02520c9003601a966b0ec6010a001c0bf016e1e4c0008567008a0d7400180f301da1da40724003817e000c00080f3016e001407680e5002e006c01d80408007000408c8068800302dc0068013000600cc05f8005002a036407f810b023a5844771800101b608a402b80b901fa0434025400180260124019811d01fe040c05b800d0006000405f8455000a039c00c801f009d006671482bb02221bca00ac0b7001a004c0018001003200cc00e80092b62248c3e4801300ba02dc0098001003202fc22a8031016e003400980030236) (q (ReplayFast.packedGroup 3 0x45400286e31e7605140ad8eeb00b6375a004c00100c600143718f3b02a23aba000c001014e01a2003c00101f5000e00080090226035407980e301e2000c314804708b2001c002800a800f00240018113232d000e000800501de0024000804d0166003400180272326032c04880e90ed21d8c2b781eb000e020401e400d81e6035c96040098002001408f8001019a001404c800100520164036800301b203cc051815d02a2049c0068009071e4b22006cebb012e3b1a001c001000a038c07a80ae800300040798033017e02dc002800301b6003401b830f262a187407a852f24de154c050845901f2192c37295be801b) (ReplayFast.packedGroup 0 0x12001c001800100c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35186 : (runProg 6 (evenMask 217) (s35186,get4 s35186 0) p35186).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [12] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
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
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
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
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h24 h39 h44 h56 h62 h64 h72 h79 h80 h103 h108 h120 h124 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s35186 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,(R (R Z7577 u24 24) u64 64),(R u1 Z3 1)⟩,⟨Z992,Z4650,Z992,Z992⟩,⟨(R u93 Z1594 93),Z5774,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2475,Z6858,Z2475,Z2475⟩⟩,⟨⟨(R u72 Z174 72),Z3800,Z7706,(R u72 Z174 72)⟩,⟨Z1134,Z5151,Z1134,Z1134⟩,⟨Z1824,Z6212,Z1824,Z1824⟩,⟨(R u113 Z2612 113),(R Z7173 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4171,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1325,Z5437,Z1325,Z1325⟩,⟨(R u39 Z1998 39),(R Z6480 u24 24),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z7376 u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4432,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1441,Z5589,Z1441,Z1441⟩,⟨(R Z2240 u108 108),Z6759,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7480 u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,Z7623,(R u65 Z28 65)⟩,⟨Z1021,Z4708,Z1021,Z1021⟩,⟨Z1654,Z5942,Z1654,Z1654⟩,⟨(R u113 Z2508 113),(R Z6938 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3854,Z7739,(R u72 Z276 72)⟩,⟨(R Z1169 u24 24),Z5317,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1847,(R Z6296 u80 80),Z1847,Z1847⟩,⟨(R Z2677 u120 120),(R Z7215 u24 24),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z507 u76 76),Z4278,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1353,Z5468,Z1353,Z1353⟩,⟨(R u72 Z2069 72),Z6540,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R Z2970 u60 60),(R Z7412 u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4495,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1475 29),Z5618,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2303 45),(R Z6785 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3300,(R Z7501 u24 24),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3682,(R Z7646 u24 24),(R u65 Z62 65)⟩,⟨Z1037,Z5096,Z1037,Z1037⟩,⟨Z1735,Z6012,Z1735,Z1735⟩,⟨(R u49 Z2525 49),Z7027,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u39 Z319 39),Z3882,Z7782,(R u39 Z319 39)⟩,⟨Z1197,Z5353,Z1197,Z1197⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6352,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2750 56),Z7257,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u12 Z570 12),Z4327,(R u12 Z570 12),(R u12 Z570 12)⟩,⟨Z1384,Z5515,Z1384,Z1384⟩,⟨(R u44 Z2152 44),Z6613,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z3029 124),(R (R (R Z7433 u24 24) u64 64) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z922,Z4535,Z922,Z922⟩,⟨(R u29 Z1501 29),Z5665,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2331 45),Z6807,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3359,Z7527,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3741,(R Z7678 u24 24),(R u1 Z102 1)⟩,⟨(R u93 Z1088 93),Z5122,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u39 Z1770 39),(R Z6124 u24 24),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2557 113),Z7087,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z392 72),Z4146,Z7835,(R u72 Z392 72)⟩,⟨(R u29 Z1255 29),Z5402,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1962,Z6412,Z1962,Z1962⟩,⟨(R u56 Z2796 56),Z7311,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u12 Z586 12),Z4378,(R u12 Z586 12),(R u12 Z586 12)⟩,⟨Z1409,Z5544,Z1409,Z1409⟩,⟨(R u44 Z2194 44),(R Z6697 u64 64),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u124 Z3087 124),(R (R Z7452 u64 64) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z959,Z4572,Z959,Z959⟩,⟨(R Z1552 u126 126),Z5718,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2383 45),Z6833,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3498,(R Z7556 u64 64),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3578,Z7583,(R u1 Z12 1)⟩,⟨Z999,Z4655,Z999,Z999⟩,⟨(R (R Z1628 u24 24) u64 64),Z5797,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R Z2485 u80 80),Z6870,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z191 u76 76),Z3829,Z7718,(R Z191 u76 76)⟩,⟨Z1140,Z5159,Z1140,Z1140⟩,⟨Z1828,Z6228,Z1828,Z1828⟩,⟨(R u113 Z2616 113),(R Z7192 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u12 Z471 12),Z4188,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1330,Z5445,Z1330,Z1330⟩,⟨(R u39 Z2003 39),(R (R Z6492 u24 24) u64 64),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u49 Z2895 49),Z7390,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4447,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u124 Z1448 124),Z5597,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z6764 u80 80),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7484 u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R Z7631 u64 64),(R u65 Z32 65)⟩,⟨Z1025,Z5079,Z1025,Z1025⟩,⟨(R Z1658 u80 80),Z5964,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2512 113),Z6950,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3861,Z7744,(R u72 Z284 72)⟩,⟨(R Z1173 u24 24),Z5322,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1854,(R Z6308 u80 80),Z1854,Z1854⟩,⟨(R u113 Z2713 113),(R Z7230 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z511 u76 76),Z4287,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1357,Z5476,Z1357,Z1357⟩,⟨Z2083,Z6560,Z2083,Z2083⟩,⟨(R u124 Z2987 124),(R Z7419 u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4515,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1484 93),Z5632,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),(R Z6790 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3318,(R Z7507 u24 24),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3704,(R Z7652 u24 24),(R u65 Z66 65)⟩,⟨Z1041,Z5103,Z1041,Z1041⟩,⟨Z1750,(R Z6028 u64 64),Z1750,Z1750⟩,⟨(R u49 Z2529 49),Z7054,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z3886,(R Z7790 u64 64),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1228,Z5366,Z1228,Z1228⟩,⟨Z1924,Z6364,Z1924,Z1924⟩,⟨Z2770,Z7268,Z2770,Z2770⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4334,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨Z1389,Z5523,Z1389,Z1389⟩,⟨Z2171,(R Z6628 u64 64),Z2171,Z2171⟩,⟨(R u124 Z3033 124),(R Z7438 u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z930,Z4552,Z930,Z930⟩,⟨(R u29 Z1505 29),Z5674,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6814,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3385,Z7534,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,(R (R Z7686 u24 24) u64 64),(R u65 Z116 65)⟩,⟨Z1102,Z5129,Z1102,Z1102⟩,⟨Z1801,Z6140,Z1801,Z1801⟩,⟨(R u49 Z2577 49),Z7093,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4152,Z7844,(R (R u72 Z401 72) u80 80)⟩,⟨(R u93 Z1286 93),Z5418,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1971,Z6432,Z1971,Z1971⟩,⟨Z2828,(R Z7337 u24 24),Z2828,Z2828⟩⟩,⟨⟨Z671,Z4399,Z671,Z671⟩,⟨Z1413,Z5552,Z1413,Z1413⟩,⟨Z2203,(R Z6712 u64 64),Z2203,Z2203⟩,⟨(R u124 Z3096 124),(R Z7458 u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z968,Z4594,Z968,Z968⟩,⟨(R u29 Z1557 29),Z5732,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2394 45),Z6839,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3506,Z7562,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,(R Z7596 u64 64),(R u65 Z20 65)⟩,⟨Z1009,Z4672,Z1009,Z1009⟩,⟨(R (R Z1632 u24 24) u64 64),Z5810,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u49 Z2496 49),(R Z6877 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3842,(R Z7726 u64 64),(R u65 Z232 65)⟩,⟨Z1145,Z5173,Z1145,Z1145⟩,⟨(R u44 Z1832 44),Z6252,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u56 Z2641 56),(R Z7198 u80 80),(R u56 Z2641 56),(R u56 Z2641 56)⟩⟩,⟨⟨Z491,Z4260,Z491,Z491⟩,⟨Z1344,Z5455,Z1344,Z1344⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6512,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u113 Z2927 113),(R Z7400 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4466,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u124 Z1457 124),Z5602,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u44 Z2253 44),Z6775,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3242,(R Z7489 u24 24),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,(R Z7637 u24 24),(R u1 Z38 1)⟩,⟨Z1029,Z5087,Z1029,Z1029⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5976,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2516 113),(R Z6959 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3874,(R Z7758 u64 64),(R u72 Z288 72)⟩,⟨Z1180,Z5335,Z1180,Z1180⟩,⟨Z1863,(R Z6316 u80 80),Z1863,Z1863⟩,⟨Z2731,(R Z7236 u24 24),Z2731,Z2731⟩⟩,⟨⟨(R u79 Z551 79),Z4294,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1362,Z5493,Z1362,Z1362⟩,⟨(R u109 Z2116 109),Z6580,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3012,(R (R Z7424 u24 24) u80 80),Z3012,Z3012⟩⟩,⟨⟨Z897,Z4520,Z897,Z897⟩,⟨(R u93 Z1489 93),Z5642,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),(R Z6794 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3331,Z7514,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3725,(R (R Z7659 u24 24) u64 64),(R u65 Z70 65)⟩,⟨(R u29 Z1051 29),Z5109,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1755,Z6068,Z1755,Z1755⟩,⟨(R u113 Z2549 113),(R Z7078 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4132,(R Z7807 u64 64),(R u79 Z343 79)⟩,⟨(R u72 Z1233 72),Z5376,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z1943,Z6384,Z1943,Z1943⟩,⟨(R Z2783 u120 120),Z7284,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z4346,(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,⟨Z1395,Z5531,Z1395,Z1395⟩,⟨(R Z2183 u108 108),Z6668,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3043,(R (R Z7443 u64 64) u80 80),Z3043,Z3043⟩⟩,⟨⟨Z934,Z4563,Z934,Z934⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5692,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6820 u24 24),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3455,Z7540,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,Z7691,(R u65 Z126 65)⟩,⟨(R Z1119 u24 24),Z5138,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1815,(R Z6168 u64 64),Z1815,Z1815⟩,⟨(R u49 Z2588 49),(R (R Z7117 u24 24) u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z4162,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨(R u93 Z1299 93),Z5424,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1975,(R Z6448 u64 64),Z1975,Z1975⟩,⟨(R (R Z2836 u103 103) u120 120),Z7345,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z694,Z4418,Z694,Z694⟩,⟨Z1418,Z5566,Z1418,Z1418⟩,⟨Z2230,Z6750,Z2230,Z2230⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z7463 u80 80),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z980,Z4599,Z980,Z980⟩,⟨(R u93 Z1580 93),Z5742,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6844,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3528,(R Z7568 u24 24),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3616,(R Z7611 u64 64),(R u65 Z24 65)⟩,⟨Z1017,Z4691,Z1017,Z1017⟩,⟨Z1645,Z5856,Z1645,Z1645⟩,⟨(R u49 Z2504 49),(R Z6905 u24 24),(R u49 Z2504 49),(R u49 Z2504 49)⟩⟩,⟨⟨Z267,Z3848,Z7735,Z267⟩,⟨Z1160,Z5186,Z1160,Z1160⟩,⟨(R u44 Z1836 44),Z6276,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u124 Z2663 124),(R Z7203 u24 24),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z503,Z4274,Z503,Z503⟩,⟨Z1348,Z5463,Z1348,Z1348⟩,⟨(R u56 Z2042 56),Z6524,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2946,(R Z7407 u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z796 12),Z4476,(R u12 Z796 12),(R u12 Z796 12)⟩,⟨(R u29 Z1470 29),Z5610,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R u44 Z2263 44) u60 60),(R (R Z6781 u24 24) u80 80),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3261,Z7495,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,(R Z7641 u24 24),(R u1 Z42 1)⟩,⟨Z1033,Z5091,Z1033,Z1033⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5992,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z6981 u24 24) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z293,Z3878,(R Z7765 u64 64),Z293⟩,⟨Z1190,Z5345,Z1190,Z1190⟩,⟨(R Z1868 u108 108),(R Z6341 u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u62 Z2743 62),Z7248,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R Z562 u76 76),Z4314,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1378,Z5509,Z1378,Z1378⟩,⟨Z2136,Z6596,Z2136,Z2136⟩,⟨(R Z3023 u60 60),(R (R Z7429 u24 24) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z907,Z4530,Z907,Z907⟩,⟨(R u93 Z1495 93),Z5657,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),Z6801,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3341,(R Z7521 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,(R (R Z7666 u24 24) u64 64),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),Z5116,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1761,Z6088,Z1761,Z1761⟩,⟨(R u113 Z2553 113),(R Z7083 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 Z385 72),Z4138,(R Z7811 u64 64),(R u72 Z385 72)⟩,⟨(R u72 Z1241 72),Z5385,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z1951,(R Z6400 u64 64),Z1951,Z1951⟩,⟨Z2787,(R Z7296 u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u12 Z582 12),Z4351,(R u12 Z582 12),(R u12 Z582 12)⟩,⟨Z1403,Z5536,Z1403,Z1403⟩,⟨Z2187,(R Z6685 u64 64),Z2187,Z2187⟩,⟨(R u124 Z3080 124),(R Z7448 u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z945,Z4567,Z945,Z945⟩,⟨(R u93 Z1529 93),Z5710,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2360 109),(R (R Z6828 u24 24) u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3491,Z7544,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,Z7699,(R u65 Z130 65)⟩,⟨Z1125,Z5143,Z1125,Z1125⟩,⟨(R u44 Z1820 44),Z6192,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2602 113),Z7163,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4167,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1316,Z5432,Z1316,Z1316⟩,⟨(R u39 Z1984 39),(R Z6460 u24 24),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 Z2841 56),Z7353,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z715,Z4426,Z715,Z715⟩,⟨(R u12 Z1425 12),Z5576,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R Z2236 u108 108),Z6754,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7475 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z986,Z4604,Z986,Z986⟩,⟨(R u93 Z1590 93),Z5760,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2435,Z6851,Z2435,Z2435⟩,⟨Z3538,(R Z7573 u24 24),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,Z7578,(R u1 Z5 1)⟩,⟨Z993,Z4651,Z993,Z993⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5778,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R Z2482 u108 108),Z6859,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u72 Z179 72),Z3823,Z7707,(R u72 Z179 72)⟩,⟨Z1135,Z5152,Z1135,Z1135⟩,⟨Z1825,Z6216,Z1825,Z1825⟩,⟨(R u113 Z2613 113),(R Z7188 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z455 u77 77),Z4172,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1327,Z5438,Z1327,Z1327⟩,⟨(R u39 Z1999 39),(R Z6481 u24 24),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z7383,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4434,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u124 Z1443 124),Z5591,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2241,Z6760,Z2241,Z2241⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7481 u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,Z7625,(R u65 Z29 65)⟩,⟨Z1022,Z5073,Z1022,Z1022⟩,⟨(R Z1655 u80 80),Z5946,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2509 113),(R Z6941 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3855,(R Z7740 u64 64),(R u72 Z277 72)⟩,⟨(R Z1170 u24 24),Z5318,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1848,(R (R Z6301 u24 24) u80 80),Z1848,Z1848⟩,⟨Z2681,Z7216,Z2681,Z2681⟩⟩,⟨⟨(R Z508 u76 76),Z4280,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1354,Z5472,Z1354,Z1354⟩,⟨(R u72 Z2071 72),Z6548,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u124 Z2975 124),(R Z7413 u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4496,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1477 29),Z5619,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2305 45),(R Z6787 u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3309 124),(R Z7503 u24 24),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3684,(R Z7647 u24 24),(R u65 Z63 65)⟩,⟨Z1038,Z5097,Z1038,Z1038⟩,⟨Z1736,Z6016,Z1736,Z1736⟩,⟨(R u49 Z2526 49),Z7029,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z3883,(R Z7786 u64 64),(R (R Z321 u8 8) u15 15)⟩,⟨Z1198,Z5357,Z1198,Z1198⟩,⟨(R u109 Z1905 109),(R Z6353 u24 24),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u62 Z2751 62),Z7260,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u12 Z571 12),Z4328,(R u12 Z571 12),(R u12 Z571 12)⟩,⟨Z1385,Z5516,Z1385,Z1385⟩,⟨Z2156,Z6616,Z2156,Z2156⟩,⟨(R u124 Z3030 124),(R Z7434 u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z923,Z4536,Z923,Z923⟩,⟨(R u29 Z1502 29),Z5666,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6810,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3372,(R Z7530 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,(R Z7680 u24 24),(R u1 Z103 1)⟩,⟨Z1091,Z5126,Z1091,Z1091⟩,⟨Z1789,Z6128,Z1789,Z1789⟩,⟨(R u113 Z2558 113),Z7089,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z395 72),Z4147,(R Z7836 u64 64),(R u72 Z395 72)⟩,⟨(R u29 Z1266 29),Z5403,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1963,Z6416,Z1963,Z1963⟩,⟨(R u56 (R u39 Z2797 39) 56),Z7312,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4379,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1410,Z5545,Z1410,Z1410⟩,⟨(R u44 Z2197 44),(R Z6700 u64 64),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3089 124),(R Z7453 u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z960,Z4586,Z960,Z960⟩,⟨Z1553,Z5719,Z1553,Z1553⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6834,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3501,Z7557,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3589,Z7584,(R u1 Z14 1)⟩,⟨Z1003,Z4656,Z1003,Z1003⟩,⟨(R Z1629 u64 64),Z5801,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6873 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3830,Z7719,(R u1 Z195 1)⟩,⟨Z1142,Z5160,Z1142,Z1142⟩,⟨(R u44 Z1829 44),(R Z6232 u64 64),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2617 113),(R Z7194 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u12 Z472 12),Z4254,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1335,Z5448,Z1335,Z1335⟩,⟨Z2030,Z6496,Z2030,Z2030⟩,⟨(R u49 Z2901 49),(R Z7391 u64 64),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4450,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨Z1450,Z5598,Z1450,Z1450⟩,⟨(R u44 Z2247 44),Z6768,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7485 u64 64) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R Z7633 u24 24),(R u65 Z34 65)⟩,⟨Z1026,Z5081,Z1026,Z1026⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5968,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2513 113),Z6951,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3866,(R Z7747 u64 64),(R u72 Z285 72)⟩,⟨Z1175,Z5326,Z1175,Z1175⟩,⟨Z1856,(R Z6309 u80 80),Z1856,Z1856⟩,⟨(R u113 Z2714 113),(R Z7232 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z512,Z4288,Z512,Z512⟩,⟨Z1358,Z5480,Z1358,Z1358⟩,⟨(R u45 Z2084 45),Z6564,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2988 124),(R Z7421 u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4516,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1485 93),Z5633,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),(R Z6791 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3325,(R Z7508 u24 24),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,(R Z7654 u24 24),(R u65 Z67 65)⟩,⟨Z1042,Z5104,Z1042,Z1042⟩,⟨Z1751,Z6036,Z1751,Z1751⟩,⟨(R u49 Z2530 49),(R Z7068 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u72 Z332 72),Z3955,(R Z7793 u64 64),(R u72 Z332 72)⟩,⟨Z1229,Z5368,Z1229,Z1229⟩,⟨Z1936,Z6365,Z1936,Z1936⟩,⟨Z2779,Z7278,Z2779,Z2779⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z4336,(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨Z1391,Z5525,Z1391,Z1391⟩,⟨Z2179,Z6656,Z2179,Z2179⟩,⟨(R u124 Z3034 124),(R Z7439 u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z931,Z4555,Z931,Z931⟩,⟨(R u29 Z1506 29),Z5675,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2336 45),(R Z6817 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3433,Z7535,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R (R Z7687 u24 24) u64 64),(R u65 Z117 65)⟩,⟨Z1114,Z5132,Z1114,Z1114⟩,⟨(R Z1812 u103 103),Z6148,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2578 49),(R Z7094 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z402 72),Z4154,(R Z7845 u64 64),(R u72 Z402 72)⟩,⟨(R u93 Z1287 93),Z5419,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1972,Z6436,Z1972,Z1972⟩,⟨Z2831,(R Z7339 u24 24),Z2831,Z2831⟩⟩,⟨⟨Z682,Z4402,Z682,Z682⟩,⟨Z1414,Z5553,Z1414,Z1414⟩,⟨Z2209,Z6727,Z2209,Z2209⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7459 u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z969,Z4595,Z969,Z969⟩,⟨(R u29 Z1564 29),Z5733,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6840,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3510,(R Z7563 u64 64),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R Z7604 u64 64),(R u65 Z21 65)⟩,⟨(R Z1011 u24 24),Z4675,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1639,Z5838,Z1639,Z1639⟩,⟨(R u49 Z2497 49),(R Z6880 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3843,(R Z7729 u64 64),(R u65 Z233 65)⟩,⟨Z1146,Z5177,Z1146,Z1146⟩,⟨(R u44 Z1833 44),Z6256,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u56 Z2647 56),(R Z7199 u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z492,Z4262,Z492,Z492⟩,⟨Z1345,Z5457,Z1345,Z1345⟩,⟨(R u39 Z2035 39),Z6513,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2933 113),(R Z7402 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z789 12),Z4470,(R u12 Z789 12),(R u12 Z789 12)⟩,⟨(R Z1460 u76 76),Z5603,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z6778 u64 64),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3246,Z7490,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,(R Z7638 u24 24),(R u1 Z39 1)⟩,⟨Z1030,Z5088,Z1030,Z1030⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5980,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2517 113),(R Z6971 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3875,Z7759,(R u72 Z289 72)⟩,⟨Z1181,Z5339,Z1181,Z1181⟩,⟨(R Z1865 u108 108),(R Z6328 u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2734,(R (R Z7237 u24 24) u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u79 Z555 79),Z4296,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1368,Z5494,Z1368,Z1368⟩,⟨(R u109 Z2122 109),Z6584,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3018,(R (R Z7425 u24 24) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z900,Z4526,Z900,Z900⟩,⟨(R u93 Z1490 93),Z5646,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2320 109),Z6795,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3335,Z7516,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3726,(R Z7661 u24 24),(R u65 Z71 65)⟩,⟨(R u29 Z1056 29),Z5110,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1756,Z6072,Z1756,Z1756⟩,⟨(R u113 Z2550 113),(R Z7080 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z380 72),Z4134,Z7808,(R u72 Z380 72)⟩,⟨(R u72 Z1235 72),Z5377,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z1945,Z6388,Z1945,Z1945⟩,⟨(R (R Z2784 u120 120) u126 126),Z7285,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u12 Z579 12),Z4347,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1396,Z5532,Z1396,Z1396⟩,⟨(R Z2184 u108 108),(R Z6672 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3044,(R Z7444 u80 80),Z3044,Z3044⟩⟩,⟨⟨Z936,Z4564,Z936,Z936⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5697,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2356 109),(R Z6823 u24 24),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3456,Z7541,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3767,Z7692,(R u65 Z127 65)⟩,⟨(R Z1121 u24 24),Z5139,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1817 u103 103),Z6180,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2589 49),(R Z7127 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4163,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1304,Z5425,Z1304,Z1304⟩,⟨Z1976,(R Z6452 u24 24),Z1976,Z1976⟩,⟨(R (R Z2837 u103 103) u120 120),Z7348,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z695,Z4419,Z695,Z695⟩,⟨(R u12 Z1419 12),Z5567,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2232,Z6751,Z2232,Z2232⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z7464 u80 80),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z983,Z4600,Z983,Z983⟩,⟨(R u93 Z1581 93),Z5746,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2420 109),(R Z6847 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3531,(R Z7569 u24 24),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3617,Z7618,(R u65 Z25 65)⟩,⟨Z1018,Z4692,Z1018,Z1018⟩,⟨Z1647,Z5890,Z1647,Z1647⟩,⟨(R u49 Z2505 49),(R (R Z6934 u24 24) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3849,Z7736,(R Z269 u8 8)⟩,⟨Z1161,Z5313,Z1161,Z1161⟩,⟨Z1837,Z6284,Z1837,Z1837⟩,⟨(R u124 Z2668 124),Z7206,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z504,Z4275,Z504,Z504⟩,⟨Z1349,Z5464,Z1349,Z1349⟩,⟨(R u56 Z2044 56),Z6528,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 Z2953 62),(R Z7409 u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z830,Z4486,Z830,Z830⟩,⟨(R u29 Z1471 29),Z5611,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2297 45),(R Z6782 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3263,Z7496,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3677,(R (R Z7642 u24 24) u64 64),(R u1 Z43 1)⟩,⟨Z1034,Z5092,Z1034,Z1034⟩,⟨Z1712,Z5996,Z1712,Z1712⟩,⟨Z2522,Z6987,Z2522,Z2522⟩⟩,⟨⟨Z298,Z3879,Z7770,Z298⟩,⟨Z1193,Z5346,Z1193,Z1193⟩,⟨(R Z1869 u108 108),(R Z6344 u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u62 (R u56 Z2745 56) 62),Z7249,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R u12 Z567 12),Z4318,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1380,Z5510,Z1380,Z1380⟩,⟨(R u44 Z2147 44),(R Z6600 u64 64),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z3024 u60 60),(R (R Z7430 u24 24) u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z908,Z4531,Z908,Z908⟩,⟨(R u93 Z1497 93),Z5658,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6802,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3351,Z7522,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3737,(R Z7673 u24 24),(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),Z5117,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1762,Z6092,Z1762,Z1762⟩,⟨(R u113 Z2554 113),Z7084,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z386 72),Z4139,(R Z7814 u64 64),(R u72 Z386 72)⟩,⟨(R u72 Z1244 72),Z5389,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z1954,(R Z6401 u24 24),Z1954,Z1954⟩,⟨(R u56 Z2791 56),(R Z7298 u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u44 (R u12 Z583 12) 44),Z4352,(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,⟨Z1406,Z5537,Z1406,Z1406⟩,⟨(R Z2188 u108 108),(R Z6688 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3082 124),(R Z7449 u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z953,Z4568,Z953,Z953⟩,⟨(R u93 Z1531 93),Z5711,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2362 109),Z6829,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3493,(R Z7545 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z141,Z3794,Z7700,Z141⟩,⟨Z1128,Z5147,Z1128,Z1128⟩,⟨Z1821,Z6196,Z1821,Z1821⟩,⟨(R u113 Z2603 113),Z7165,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4168,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1321,Z5433,Z1321,Z1321⟩,⟨(R u39 Z1986 39),(R Z6464 u24 24),(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u56 Z2843 56),Z7358,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z716,Z4429,Z716,Z716⟩,⟨(R u12 Z1427 12),Z5580,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R Z2237 u108 108),Z6755,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7477 u80 80),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z988,Z4618,Z988,Z988⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5768,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u44 Z2453 44),Z6853,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3540,(R Z7574 u24 24),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3574,Z7580,(R u1 Z7 1)⟩,⟨Z997,Z4652,Z997,Z997⟩,⟨Z1606,Z5782,Z1606,Z1606⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6862 u64 64),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u72 Z180 72),Z3826,Z7708,(R u72 Z180 72)⟩,⟨Z1136,Z5156,Z1136,Z1136⟩,⟨(R u44 Z1826 44),Z6220,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2614 113),(R (R Z7190 u24 24) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z459,Z4186,Z459,Z459⟩,⟨Z1328,Z5442,Z1328,Z1328⟩,⟨(R u39 Z2001 39),(R Z6484 u24 24),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z7384,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z722 u77 77),Z4442,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1444,Z5592,Z1444,Z1444⟩,⟨(R u44 Z2243 44),Z6761,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3211,(R (R Z7482 u64 64) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,(R Z7626 u64 64),(R u65 Z30 65)⟩,⟨Z1023,Z5075,Z1023,Z1023⟩,⟨(R Z1656 u80 80),Z5956,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2510 113),(R Z6942 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z281,Z3856,Z7742,Z281⟩,⟨(R Z1171 u24 24),Z5320,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1850,(R (R Z6304 u24 24) u80 80),Z1850,Z1850⟩,⟨(R u49 Z2682 49),(R Z7227 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z509 u76 76),Z4285,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1355,Z5474,Z1355,Z1355⟩,⟨(R u72 Z2074 72),Z6552,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u124 Z2976 124),(R Z7415 u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4510,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1478 29),Z5620,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6788 u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z7504 u24 24),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3686,(R Z7648 u24 24),(R u65 Z64 65)⟩,⟨Z1039,Z5101,Z1039,Z1039⟩,⟨Z1737,Z6020,Z1737,Z1737⟩,⟨(R u49 Z2527 49),(R Z7033 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z3884,Z7787,(R u79 (R u72 Z328 72) 79)⟩,⟨Z1199,Z5358,Z1199,Z1199⟩,⟨(R u109 Z1906 109),(R Z6356 u24 24),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u62 Z2752 62),Z7261,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u44 (R u12 Z572 12) 44),Z4330,(R u44 (R u12 Z572 12) 44),(R u44 (R u12 Z572 12) 44)⟩,⟨Z1386,Z5520,Z1386,Z1386⟩,⟨Z2161,Z6620,Z2161,Z2161⟩,⟨(R u124 Z3031 124),(R Z7435 u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z926,Z4550,Z926,Z926⟩,⟨(R u29 Z1503 29),Z5667,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2333 45),Z6812,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3375,Z7531,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,(R (R Z7681 u24 24) u64 64),(R u1 Z104 1)⟩,⟨Z1095,Z5127,Z1095,Z1095⟩,⟨Z1799,Z6132,Z1799,Z1799⟩,⟨Z2575,Z7090,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z398 72),Z4148,(R Z7839 u64 64),(R u72 Z398 72)⟩,⟨(R u29 Z1267 29),Z5407,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1967,Z6420,Z1967,Z1967⟩,⟨Z2802,Z7316,Z2802,Z2802⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4384,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1411,Z5546,Z1411,Z1411⟩,⟨(R u44 Z2198 44),Z6704,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z3091 124),(R Z7455 u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z962,Z4587,Z962,Z962⟩,⟨(R u29 Z1554 29),Z5720,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2385 45),Z6835,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3503,Z7559,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,(R Z7587 u64 64),(R u1 Z18 1)⟩,⟨Z1004,Z4670,Z1004,Z1004⟩,⟨(R (R Z1630 u24 24) u64 64),Z5802,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6874,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3831,Z7723,(R u65 Z221 65)⟩,⟨Z1143,Z5164,Z1143,Z1143⟩,⟨Z1830,Z6240,Z1830,Z1830⟩,⟨Z2628,(R Z7196 u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u12 Z475 12),Z4256,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1336,Z5449,Z1336,Z1336⟩,⟨(R u39 Z2031 39),Z6500,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u49 Z2902 49),(R Z7398 u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4451,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u124 Z1452 124),Z5599,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6770,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7486 u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3642,(R Z7634 u24 24),Z35⟩,⟨Z1027,Z5082,Z1027,Z1027⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5969 u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2514 113),Z6955,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3868,Z7754,(R u72 Z286 72)⟩,⟨Z1178,Z5328,Z1178,Z1178⟩,⟨Z1857,(R Z6312 u80 80),Z1857,Z1857⟩,⟨(R u113 Z2719 113),(R Z7233 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z522 12),Z4290,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1359,Z5488,Z1359,Z1359⟩,⟨Z2107,(R Z6568 u64 64),Z2107,Z2107⟩,⟨(R Z2997 u126 126),(R (R Z7422 u64 64) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z883,Z4518,Z883,Z883⟩,⟨(R u93 Z1486 93),Z5637,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2316 109),(R (R Z6792 u64 64) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3326,(R (R Z7511 u24 24) u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R Z7655 u24 24),(R u65 Z68 65)⟩,⟨(R u29 Z1044 29),Z5106,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1753,(R Z6056 u24 24),Z1753,Z1753⟩,⟨(R u49 Z2531 49),(R (R Z7070 u24 24) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z4126,(R Z7795 u64 64),(R u79 (R u72 Z334 72) 79)⟩,⟨(R u72 Z1230 72),Z5373,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z1937,Z6368,Z1937,Z1937⟩,⟨(R (R Z2781 u120 120) u126 126),Z7279,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u12 Z576 12),Z4342,(R u12 Z576 12),(R u12 Z576 12)⟩,⟨Z1392,Z5526,Z1392,Z1392⟩,⟨Z2180,Z6660,Z2180,Z2180⟩,⟨(R u124 Z3035 124),(R Z7440 u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z932,Z4556,Z932,Z932⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5679,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6818 u24 24),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3451,Z7536,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,Z7688,(R u65 Z118 65)⟩,⟨(R Z1117 u24 24),Z5133,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1813 u103 103),Z6152,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2579 49),(R Z7108 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z4155,(R Z7847 u64 64),(R (R u72 Z403 72) u80 80)⟩,⟨(R u93 Z1292 93),Z5420,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1973,Z6440,Z1973,Z1973⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7342 u24 24) u64 64),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z688,Z4403,Z688,Z688⟩,⟨Z1415,Z5554,Z1415,Z1415⟩,⟨Z2215,Z6748,Z2215,Z2215⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z7460 u64 64) u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z971,Z4596,Z971,Z971⟩,⟨(R u29 Z1566 29),Z5737,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2409 109),Z6842,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3512,(R Z7565 u64 64),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,Z7607,(R u65 Z22 65)⟩,⟨(R Z1014 u24 24),Z4676,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1641,Z5842,Z1641,Z1641⟩,⟨(R u49 Z2500 49),(R Z6882 u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3845,(R Z7731 u64 64),(R Z244 u77 77)⟩,⟨Z1147,Z5178,Z1147,Z1147⟩,⟨Z1834,Z6264,Z1834,Z1834⟩,⟨(R Z2652 u60 60),(R Z7200 u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z495,Z4266,Z495,Z495⟩,⟨Z1346,Z5458,Z1346,Z1346⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6516,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u113 Z2934 113),(R Z7403 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z790 12),Z4472,(R u12 Z790 12),(R u12 Z790 12)⟩,⟨(R u29 Z1468 29),Z5607,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u44 (R u12 Z2257 12) 44),(R Z6779 u80 80),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3258,Z7492,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,(R Z7639 u24 24),(R u1 Z40 1)⟩,⟨Z1031,Z5089,Z1031,Z1031⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5984 u24 24),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6973 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z290,Z3876,Z7761,Z290⟩,⟨Z1183,Z5340,Z1183,Z1183⟩,⟨(R Z1866 u108 108),(R Z6332 u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u62 (R u56 Z2736 56) 62),Z7243,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R u79 Z556 79),Z4310,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1369,Z5498,Z1369,Z1369⟩,⟨(R u109 Z2128 109),Z6588,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3020 u60 60),(R (R Z7426 u24 24) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z905,Z4527,Z905,Z905⟩,⟨(R u93 Z1492 93),Z5653,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),Z6798,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3337,Z7517,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z87,Z3729,(R Z7662 u24 24),Z87⟩,⟨(R u29 Z1057 29),Z5114,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1759,Z6080,Z1759,Z1759⟩,⟨(R u113 Z2551 113),(R (R Z7081 u64 64) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z382 72),Z4135,Z7809,(R u72 Z382 72)⟩,⟨Z1238,Z5381,Z1238,Z1238⟩,⟨Z1948,Z6392,Z1948,Z1948⟩,⟨(R Z2785 u126 126),(R Z7286 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4349,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1400,Z5533,Z1400,Z1400⟩,⟨(R Z2185 u108 108),Z6676,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3051,(R Z7445 u80 80),Z3051,Z3051⟩⟩,⟨⟨Z941,Z4565,Z941,Z941⟩,⟨(R u93 Z1527 93),Z5701,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2357 109),(R Z6824 u24 24),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3458,Z7542,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R Z7696 u64 64),(R u65 Z128 65)⟩,⟨Z1122,Z5141,Z1122,Z1122⟩,⟨Z1818,Z6184,Z1818,Z1818⟩,⟨(R u49 Z2590 49),(R Z7136 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4164,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1307,Z5426,Z1307,Z1307⟩,⟨(R u39 Z1981 39),(R Z6456 u24 24),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R (R Z2838 u103 103) u120 120),Z7349,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z696,Z4420,Z696,Z696⟩,⟨(R u12 Z1421 12),Z5571,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2233,(R Z6752 u24 24),Z2233,Z2233⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7466 u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z984,Z4602,Z984,Z984⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5754,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6848,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3533,(R Z7570 u24 24),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3618,Z7619,(R u65 Z26 65)⟩,⟨Z1019,Z4706,Z1019,Z1019⟩,⟨Z1650,(R Z5906 u24 24),Z1650,Z1650⟩,⟨(R u113 Z2506 113),(R Z6935 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3850,Z7737,(R Z270 u8 8)⟩,⟨Z1165,Z5314,Z1165,Z1165⟩,⟨(R u44 Z1838 44),Z6288,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u124 Z2669 124),Z7207,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z505,Z4276,Z505,Z505⟩,⟨Z1350,Z5466,Z1350,Z1350⟩,⟨(R u56 Z2047 56),(R Z6532 u64 64),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 Z2964 62),(R (R Z7410 u64 64) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4487,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1473 29),Z5612,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2299 45),(R Z6783 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3296 124),Z7497,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3679,(R Z7643 u24 24),(R u1 Z44 1)⟩,⟨Z1035,Z5093,Z1035,Z1035⟩,⟨Z1733,Z6000,Z1733,Z1733⟩,⟨(R u49 Z2523 49),Z6988,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z300,Z3880,Z7771,Z300⟩,⟨Z1195,Z5347,Z1195,Z1195⟩,⟨(R Z1870 u108 108),(R (R Z6345 u64 64) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u62 (R u56 Z2748 56) 62),Z7252,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R u12 Z568 12),Z4322,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1381,Z5512,Z1381,Z1381⟩,⟨(R u44 Z2150 44),Z6608,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z3026 124),(R (R Z7431 u24 24) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z920,Z4532,Z920,Z920⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5662,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2329,(R Z6805 u64 64),Z2329,Z2329⟩,⟨Z3352,Z7523,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3738,(R Z7674 u24 24),(R u1 Z100 1)⟩,⟨(R u93 Z1082 93),Z5120,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1763,(R Z6100 u64 64),Z1763,Z1763⟩,⟨(R u113 Z2555 113),Z7085,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z389 72),Z4142,(R Z7816 u64 64),(R u72 Z389 72)⟩,⟨(R Z1249 u120 120),Z5397,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1960,(R Z6404 u24 24),Z1960,Z1960⟩,⟨(R u56 Z2792 56),(R Z7303 u80 80),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u44 (R u12 Z584 12) 44),Z4366,(R u44 (R u12 Z584 12) 44),(R u44 (R u12 Z584 12) 44)⟩,⟨Z1407,Z5541,Z1407,Z1407⟩,⟨Z2189,Z6692,Z2189,Z2189⟩,⟨(R u124 Z3083 124),(R Z7450 u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z954,Z4569,Z954,Z954⟩,⟨(R u93 Z1532 93),Z5712,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2364 109),Z6830,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3495,Z7552,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3797,Z7701,(R u12 Z161 12)⟩,⟨Z1132,Z5148,Z1132,Z1132⟩,⟨Z1822,Z6200,Z1822,Z1822⟩,⟨(R u113 Z2604 113),(R Z7166 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4169,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1322,Z5434,Z1322,Z1322⟩,⟨(R u39 Z1987 39),(R Z6472 u24 24),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 Z2846 56),Z7366,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4430,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u12 Z1430 12),Z5587,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R Z2238 u108 108),Z6756,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7478 u64 64) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z989,Z4619,Z989,Z989⟩,⟨(R u93 Z1592 93),Z5769,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2459 u64 64),(R Z6855 u64 64),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3563,(R Z7575 u24 24),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3575,Z7582,(R u1 Z11 1)⟩,⟨Z998,Z4654,Z998,Z998⟩,⟨(R Z1627 u24 24),Z5796,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6869,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u72 Z186 72),Z3827,(R Z7711 u64 64),(R u72 Z186 72)⟩,⟨Z1139,Z5158,Z1139,Z1139⟩,⟨(R u44 Z1827 44),Z6224,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2615 113),(R Z7191 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u12 Z460 12),Z4187,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1329,Z5444,Z1329,Z1329⟩,⟨(R u39 Z2002 39),(R Z6488 u24 24),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z7388,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u79 Z767 79),Z4446,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u124 Z1446 124),Z5593,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u44 Z2244 44),Z6762,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7483 u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,(R Z7629 u64 64),(R u65 Z31 65)⟩,⟨Z1024,Z5078,Z1024,Z1024⟩,⟨(R Z1657 u80 80),Z5960,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2511 113),(R Z6944 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z283,Z3857,Z7743,Z283⟩,⟨(R Z1172 u24 24),Z5321,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1851,(R Z6305 u80 80),Z1851,Z1851⟩,⟨(R u113 Z2708 113),(R Z7229 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z510,Z4286,Z510,Z510⟩,⟨Z1356,Z5475,Z1356,Z1356⟩,⟨(R (R Z2077 u103 103) u120 120),Z6556,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z2986 124),(R Z7417 u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4513,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5624,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2313 109),(R Z6789 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3317,(R Z7506 u24 24),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3697,(R (R Z7651 u24 24) u64 64),(R u65 Z65 65)⟩,⟨Z1040,Z5102,Z1040,Z1040⟩,⟨Z1749,Z6024,Z1749,Z1749⟩,⟨(R u49 Z2528 49),Z7039,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z329 72),Z3885,Z7789,(R u72 Z329 72)⟩,⟨Z1200,Z5363,Z1200,Z1200⟩,⟨(R Z1920 u103 103),Z6360,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u62 Z2754 62),Z7266,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u12 Z573 12),Z4332,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1388,Z5521,Z1388,Z1388⟩,⟨Z2170,Z6624,Z2170,Z2170⟩,⟨(R u124 Z3032 124),(R Z7436 u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z927,Z4551,Z927,Z927⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5671,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2334 45),Z6813,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3382,Z7533,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R (R Z7684 u24 24) u64 64),(R u65 Z115 65)⟩,⟨Z1101,Z5128,Z1101,Z1101⟩,⟨Z1800,Z6136,Z1800,Z1800⟩,⟨(R u49 Z2576 49),Z7091,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4151,Z7843,(R (R u72 Z400 72) u80 80)⟩,⟨(R u93 Z1281 93),Z5411,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1969,Z6428,Z1969,Z1969⟩,⟨(R u39 Z2807 39),(R Z7319 u64 64),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4395,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1412,Z5550,Z1412,Z1412⟩,⟨(R u44 Z2199 44),(R Z6708 u64 64),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z3093 124),(R Z7457 u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z967,Z4588,Z967,Z967⟩,⟨(R u29 Z1555 29),Z5724,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6838 u64 64),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3505,(R Z7560 u64 64),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,Z7588,(R u65 Z19 65)⟩,⟨Z1005,Z4671,Z1005,Z1005⟩,⟨(R (R Z1631 u24 24) u64 64),Z5806,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u49 Z2493 49),Z6876,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3832,Z7725,(R u65 Z227 65)⟩,⟨Z1144,Z5172,Z1144,Z1144⟩,⟨Z1831,(R Z6248 u24 24),Z1831,Z1831⟩,⟨(R u56 Z2635 56),(R Z7197 u80 80),(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨Z478,Z4258,Z478,Z478⟩,⟨Z1341,Z5454,Z1341,Z1341⟩,⟨(R u39 Z2032 39),Z6504,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2921 113),(R (R Z7399 u24 24) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4452,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u124 Z1454 124),Z5601,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6771,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨(R Z3237 u61 61),(R (R Z7488 u64 64) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,(R Z7635 u24 24),(R u1 Z36 1)⟩,⟨Z1028,Z5083,Z1028,Z1028⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5972 u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),(R Z6958 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3873,Z7755,(R u72 Z287 72)⟩,⟨Z1179,Z5333,Z1179,Z1179⟩,⟨Z1860,(R Z6313 u80 80),Z1860,Z1860⟩,⟨(R u113 Z2720 113),(R Z7234 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4292,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1360,Z5489,Z1360,Z1360⟩,⟨(R u109 Z2110 109),Z6572,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2999,(R (R Z7423 u24 24) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z894,Z4519,Z894,Z894⟩,⟨(R u93 Z1488 93),Z5638,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2318 109),Z6793,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3328,Z7513,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,(R Z7656 u24 24),(R u65 Z69 65)⟩,⟨(R u29 Z1050 29),Z5108,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1754,Z6060,Z1754,Z1754⟩,⟨(R u49 Z2532 49),(R Z7074 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4130,Z7803,(R u79 Z340 79)⟩,⟨Z1232,Z5375,Z1232,Z1232⟩,⟨Z1940,Z6372,Z1940,Z1940⟩,⟨(R (R Z2782 u120 120) u126 126),Z7283,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u12 Z577 12),Z4343,(R u12 Z577 12),(R u12 Z577 12)⟩,⟨Z1394,Z5527,Z1394,Z1394⟩,⟨Z2182,Z6664,Z2182,Z2182⟩,⟨Z3038,(R Z7442 u80 80),Z3038,Z3038⟩⟩,⟨⟨Z933,Z4561,Z933,Z933⟩,⟨(R u29 Z1508 29),Z5688,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2338 45),(R Z6819 u24 24),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3452,(R Z7538 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,Z7689,(R u65 Z125 65)⟩,⟨(R Z1118 u24 24),Z5137,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1814 u103 103),Z6156,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2587 49),(R Z7112 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z4156,(R Z7850 u64 64),(R (R u72 Z404 72) u80 80)⟩,⟨(R u93 Z1293 93),Z5422,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1974,Z6444,Z1974,Z1974⟩,⟨(R Z2835 u120 120),Z7344,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z689,Z4404,Z689,Z689⟩,⟨(R u12 Z1416 12),Z5558,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2229,(R Z6749 u80 80),Z2229,Z2229⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7462 u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z979,Z4597,Z979,Z979⟩,⟨(R u29 Z1568 29),Z5738,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2411 109),Z6843,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3527,(R Z7567 u24 24),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,Z7608,(R u65 Z23 65)⟩,⟨Z1016,Z4690,Z1016,Z1016⟩,⟨Z1643,Z5846,Z1643,Z1643⟩,⟨(R u49 Z2502 49),Z6887,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z247,Z3847,Z7733,Z247⟩,⟨Z1148,Z5182,Z1148,Z1148⟩,⟨(R u44 Z1835 44),Z6272,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u124 Z2662 124),(R (R Z7201 u64 64) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z502,Z4270,Z502,Z502⟩,⟨Z1347,Z5459,Z1347,Z1347⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6520,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z2942,(R Z7405 u80 80),Z2942,Z2942⟩⟩,⟨⟨Z793,Z4475,Z793,Z793⟩,⟨(R u29 Z1469 29),Z5608,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u44 (R u12 Z2260 12) 44),(R Z6780 u80 80),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3260,Z7493,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,(R Z7640 u24 24),(R u1 Z41 1)⟩,⟨Z1032,Z5090,Z1032,Z1032⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5988,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6976 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z292,Z3877,(R Z7762 u64 64),Z292⟩,⟨Z1184,Z5342,Z1184,Z1184⟩,⟨Z1867,(R Z6336 u80 80),Z1867,Z1867⟩,⟨(R u62 Z2742 62),Z7244,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u79 Z557 79),Z4312,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1375,Z5502,Z1375,Z1375⟩,⟨Z2133,Z6592,Z2133,Z2133⟩,⟨(R Z3022 u60 60),(R (R Z7428 u24 24) u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z906,Z4528,Z906,Z906⟩,⟨(R u93 Z1493 93),Z5654,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),Z6800,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3339,Z7518,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,(R Z7663 u24 24),(R u1 Z89 1)⟩,⟨(R u93 Z1070 93),Z5115,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1760,Z6084,Z1760,Z1760⟩,⟨(R u113 Z2552 113),Z7082,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z383 72),Z4136,Z7810,(R u72 Z383 72)⟩,⟨(R u72 Z1239 72),Z5383,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z1949,Z6396,Z1949,Z1949⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7289 u64 64),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4350,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨Z1402,Z5535,Z1402,Z1402⟩,⟨(R Z2186 u108 108),Z6680,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3079 124),(R Z7447 u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z943,Z4566,Z943,Z943⟩,⟨(R u93 Z1528 93),Z5708,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2359 109),(R Z6825 u24 24),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3489,Z7543,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3774,Z7697,(R u65 Z129 65)⟩,⟨Z1124,Z5142,Z1124,Z1124⟩,⟨Z1819,(R Z6188 u24 24),Z1819,Z1819⟩,⟨(R u49 Z2591 49),(R Z7162 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4166,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1309,Z5430,Z1309,Z1309⟩,⟨(R u39 Z1983 39),(R Z6457 u24 24),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2839 u103 103),(R Z7352 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z714,Z4422,Z714,Z714⟩,⟨Z1424,Z5572,Z1424,Z1424⟩,⟨Z2235,Z6753,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7467 u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z985,Z4603,Z985,Z985⟩,⟨(R u93 Z1583 93),Z5756,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6850,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3536,(R Z7572 u24 24),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3619,(R Z7622 u64 64),(R u65 Z27 65)⟩,⟨Z1020,Z4707,Z1020,Z1020⟩,⟨(R Z1653 u80 80),Z5938,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2507 113),(R Z6936 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3852,Z7738,(R u72 Z275 72)⟩,⟨Z1167,Z5315,Z1167,Z1167⟩,⟨Z1845,(R Z6292 u64 64),Z1845,Z1845⟩,⟨(R u124 Z2674 124),Z7211,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z506 u76 76),Z4277,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1352,Z5467,Z1352,Z1352⟩,⟨Z2067,Z6536,Z2067,Z2067⟩,⟨(R u62 Z2965 62),(R (R Z7411 u24 24) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4494,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1474 29),Z5616,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2301 45),(R Z6784 u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3297 124),(R Z7500 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3680,(R Z7644 u24 24),(R u1 Z45 1)⟩,⟨Z1036,Z5095,Z1036,Z1036⟩,⟨Z1734,Z6008,Z1734,Z1734⟩,⟨(R u49 Z2524 49),(R Z6991 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u39 Z316 39),Z3881,(R Z7775 u64 64),(R u39 Z316 39)⟩,⟨Z1196,Z5351,Z1196,Z1196⟩,⟨Z1871,(R (R Z6348 u64 64) u80 80),Z1871,Z1871⟩,⟨(R u62 (R u56 Z2749 56) 62),Z7253,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4326,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨Z1383,Z5514,Z1383,Z1383⟩,⟨(R u44 Z2151 44),Z6612,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z3028 124),(R (R Z7432 u24 24) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z921,Z4534,Z921,Z921⟩,⟨Z1500,Z5663,Z1500,Z1500⟩,⟨(R u45 Z2330 45),(R Z6806 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3357,Z7525,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3739,(R (R Z7677 u24 24) u64 64),(R u1 Z101 1)⟩,⟨(R u93 Z1083 93),Z5121,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1765,Z6116,Z1765,Z1765⟩,⟨(R u113 Z2556 113),Z7086,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z391 72),Z4145,Z7833,(R u72 Z391 72)⟩,⟨Z1254,Z5398,Z1254,Z1254⟩,⟨Z1961,Z6408,Z1961,Z1961⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7305 u80 80),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4374,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨Z1408,Z5542,Z1408,Z1408⟩,⟨(R u44 Z2191 44),Z6696,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u124 Z3085 124),(R Z7451 u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z958,Z4571,Z958,Z958⟩,⟨(R u93 Z1534 93),Z5716,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2382,Z6831,Z2382,Z2382⟩,⟨Z3496,Z7553,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3799,(R Z7704 u64 64),(R Z164 u8 8)⟩,⟨Z1133,Z5150,Z1133,Z1133⟩,⟨(R u44 Z1823 44),Z6204,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2605 113),(R Z7169 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4170,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1323,Z5436,Z1323,Z1323⟩,⟨(R u39 Z1996 39),(R Z6476 u24 24),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u56 Z2852 56),Z7373,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4431,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1440,Z5588,Z1440,Z1440⟩,⟨(R Z2239 u108 108),Z6758,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7479 u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z991,Z4620,Z991,Z991⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5773,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨Z2469,Z6857,Z2469,Z2469⟩,⟨Z3564,(R Z7576 u24 24),Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35186 ok35186)
