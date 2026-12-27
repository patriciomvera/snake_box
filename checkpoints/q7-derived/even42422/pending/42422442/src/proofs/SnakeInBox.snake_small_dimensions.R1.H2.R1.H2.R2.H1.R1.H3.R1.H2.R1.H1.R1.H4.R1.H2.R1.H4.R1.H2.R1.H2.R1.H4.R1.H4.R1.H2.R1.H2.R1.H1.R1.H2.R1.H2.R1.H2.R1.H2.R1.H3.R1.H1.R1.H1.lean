import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s28880 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277077) (lf 57349) (lf 57349)) (node (lf 99517413499013) (lf 116558836432926) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592303) (lf 9076626821371245559816) (lf 4362592303) (lf 4362592303)) (node (lf 119311441764553) (lf 1108013066178445400) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 1122313) (lf 3375433) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 13690847308) (lf 103915460010125) (lf 103915460010125)) (node (lf 127008023044231) (lf 8707800032884510294036) (lf 127008023044231) (lf 127008023044231)) (lf 141302345474257)) (node (node (lf 14161207443) (lf 3506557) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 783713201815928862) (lf 12282388627) (lf 12282388627)) (node (lf 114912724082829) (lf 9076861023945032040484) (lf 114912724082829) (lf 114912724082829)) (lf 128108541542600)) (node (node (lf 1677893641) (lf 86869740642334) (lf 1677893641) (lf 1677893641)) (node (lf 9076626847213796245654) (lf 1008905280899776564) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470319301) (lf 8781541992974418231352) (lf 134704470319301) (lf 134704470319301)) (lf 2023543))) (node (node (node (lf 1204363) (lf 3309863) (lf 1204363) (lf 1204363)) (node (lf 1035927981531652258) (lf 100067101294636) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4362543153) (lf 1099005861554978824) (lf 4362543153) (lf 4362543153)) (lf 761931)) (node (node (lf 109961364447366) (lf 3424597) (lf 109961364447366) (lf 109961364447366)) (node (lf 91277957943850287122137102) (lf 6715326495137909162008) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 48933703852041) (lf 9076626829067826954262) (lf 48933703852041) (lf 48933703852041)) (lf 1990885)) (node (node (lf 14295441557) (lf 13087653934) (lf 14295441557) (lf 14295441557)) (node (lf 93091568025196665124454420) (lf 963857187447881758) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8707854109071898083468) (lf 9002839861568947552294) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8389501005)) (node (node (lf 119307280490633) (lf 900825483422752832) (lf 119307280490633) (lf 119307280490633)) (node (lf 3825639465) (lf 127557845057563) (lf 3825639465) (lf 3825639465)) (node (lf 48934106488855) (lf 9003074058645175894072) (lf 48934106488855) (lf 48934106488855)) (lf 1693418338862694456))) (node (node (node (lf 9463472261) (lf 3473717) (lf 9463472261) (lf 9463472261)) (node (lf 3154485291) (lf 123156980039726) (lf 3154485291) (lf 3154485291)) (node (lf 1630403) (lf 9002983962463372509196) (lf 1630403) (lf 1630403)) (lf 8389402717)) (node (node (lf 11610988683) (lf 3318163) (lf 11610988683) (lf 11610988683)) (node (lf 8781505959783715651750) (lf 7379508360984463310872) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119310502109321) (lf 7231916400593078714404) (lf 119310502109321) (lf 119310502109321)) (lf 7852564549)) (node (node (lf 84023517546408279848181766) (lf 639043) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 6936804533563976614036) (lf 963870381587218472) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436465225) (lf 1044936280431329328) (lf 5436465225) (lf 5436465225)) (lf 16040911023)) (node (node (lf 1302559) (lf 954875276826345539) (lf 1302559) (lf 1302559)) (node (lf 516157) (lf 1044917586049024008) (lf 516157) (lf 516157)) (node (lf 135804250415255) (lf 1062977068562481220) (lf 135804250415255) (lf 135804250415255)) (lf 140753462083774))) (node (node (node (lf 1543626759) (lf 3440961) (lf 1543626759) (lf 1543626759)) (node (lf 90673421238059478307651620) (lf 117659958689846) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 125908377247941) (lf 8781587005880947834894) (lf 125908377247941) (lf 125908377247941)) (lf 6375989279)) (node (node (lf 9961593105864873598982) (lf 3252619) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 11215908654132681343016) (lf 83571205849112) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15772262603) (lf 1044942876695887908) (lf 15772262603) (lf 15772262603)) (lf 7449927719)) (node (node (lf 118209782145159) (lf 810731500307120152) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802102669491) (lf 8265096202707324796972) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430150867) (lf 1062977067220303920) (lf 14430150867) (lf 14430150867)) (lf 16443662515)) (node (node (lf 158336117375000) (lf 109961363914776) (lf 158336117375000) (lf 158336117375000)) (node (lf 104466222563498) (lf 6789194527430081380360) (lf 104466222563498) (lf 104466222563498)) (node (lf 48934106603545) (lf 9076861042636729712710) (lf 48934106603545) (lf 48934106603545)) (lf 3547567)))) (node (node (node (node (lf 548869) (lf 3277079) (lf 548869) (lf 548869)) (node (lf 1026919682161262724) (lf 11543085096) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4228243487) (lf 9002893888271801679880) (lf 4228243487) (lf 4228243487)) (node (lf 119311441666201) (lf 1071986469256413292) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 9740061028098481635332) (lf 3391821) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8707655931444491223180) (lf 13691224140) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8486466154191170060422) (lf 1153051256911921172) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1153045214564942040)) (node (node (lf 46732801155093) (lf 10201096216) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638579237) (lf 7822230222052832739358) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510062301381) (lf 7674638259462424887334) (lf 121510062301381) (lf 121510062301381)) (lf 1925227)) (node (node (lf 48929945329673) (lf 900814488306475052) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953558581) (lf 1008906380411404342) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704738771093) (lf 1044949475107930168) (lf 134704738771093) (lf 134704738771093)) (lf 16577880279))) (node (node (node (lf 7158066364012550996100) (lf 3391789) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 11543363628) (lf 26940786663461) (lf 26940786663461)) (node (lf 141300197728433) (lf 9076861008551869251592) (lf 141300197728433) (lf 141300197728433)) (lf 680011)) (node (node (lf 9597722763) (lf 3408215) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155303) (lf 783709901133512728) (lf 105015240155303) (lf 105015240155303)) (node (lf 128106595147973) (lf 1153035863883120662) (lf 128106595147973) (lf 128106595147973)) (lf 1990887)) (node (node (lf 14295408773) (lf 12215148598) (lf 14295408773) (lf 14295408773)) (node (lf 134702591025331) (lf 963857189998084126) (lf 134702591025331) (lf 134702591025331)) (node (lf 61028197556295) (lf 8707800042780114944038) (lf 61028197556295) (lf 61028197556295)) (lf 130307900154029)) (node (node (lf 972861642219094152) (lf 963875879145463872) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3825541145) (lf 6051171642093026263048) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038939215151174) (lf 7674737355146901635140) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 14020088513050675347548))) (node (node (node (lf 10000375941) (lf 3424567) (lf 10000375941) (lf 10000375941)) (node (lf 11611234443) (lf 109963242962996) (lf 11611234443) (lf 11611234443)) (node (lf 46734412161093) (lf 6493992582353198022670) (lf 46734412161093) (lf 46734412161093)) (lf 15101305045)) (node (node (lf 13758472325) (lf 3473761) (lf 13758472325) (lf 13758472325)) (node (lf 8781505959233624260750) (lf 7896017195049270280216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107132035209) (lf 1044931881579446308) (lf 128107132035209) (lf 128107132035209)) (lf 16443580645)) (node (node (lf 87421443301511) (lf 14228676692) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857884217955877012) (lf 112158508154920) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510223433) (lf 9076626843361478115376) (lf 6510223433) (lf 6510223433)) (lf 7449747505)) (node (node (lf 104464276177038) (lf 117653516173379) (lf 104464276177038) (lf 104464276177038)) (node (lf 1007677) (lf 7674584199774221926408) (lf 1007677) (lf 1007677)) (node (lf 135804653068487) (lf 9076861041537218084932) (lf 135804653068487) (lf 135804653068487)) (lf 3162371))) (node (node (node (lf 4765048839) (lf 3178821) (lf 4765048839) (lf 4765048839)) (node (lf 90673421238059478307602444) (lf 112163071557696) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8412634141899923931268) (lf 9076861011850404134926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1827031)) (node (node (lf 86871016292486) (lf 3424633) (lf 86871016292486) (lf 86871016292486)) (node (lf 11879694508) (lf 8265105198911463276568) (lf 11879694508) (lf 11879694508)) (node (lf 1679437) (lf 1044949473765752868) (lf 1679437) (lf 1679437)) (lf 16040927463)) (node (node (lf 7896026202252887867526) (lf 900803493190197272) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107859607) (lf 7896017207143898185774) (lf 101717107859607) (lf 101717107859607)) (node (lf 8929188018558074372242) (lf 8781713125362212110384) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2007157)) (node (node (lf 1351843) (lf 117657945423896) (lf 1351843) (lf 1351843)) (node (lf 8389140541) (lf 7969786148149640167432) (lf 8389140541) (lf 8389140541)) (node (lf 5973401673) (lf 1062977069367787600) (lf 5973401673) (lf 5973401673)) (lf 3227913)))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 1138821) (lf 1138821)) (node (lf 56628003282983) (lf 13422362664) (lf 56628003282983) (lf 56628003282983)) (node (lf 1581247) (lf 1044949471886704648) (lf 1581247) (lf 1581247)) (node (lf 123709622395033) (lf 1108019664321953908) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 9740205152083657170950) (lf 3408207) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1433647) (lf 1015886) (lf 1433647) (lf 1433647)) (node (lf 48933166964805) (lf 1044926383081701398) (lf 48933166964805) (lf 48933166964805)) (lf 843877)) (node (node (lf 10182981059645284720644) (lf 10603749406) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 31339638464533) (lf 7896026205547059920926) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306960629957) (lf 8781442903887011250214) (lf 130306960629957) (lf 130306960629957)) (lf 16040943819)) (node (node (lf 48932092846089) (lf 94566322036780) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362543159) (lf 954868682440998976) (lf 4362543159) (lf 4362543159)) (node (lf 9003002018649834406084) (lf 8707836081472738623544) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577650871))) (node (node (node (lf 2483101701) (lf 3408175) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663433) (lf 11543740460) (lf 26940786663433) (lf 26940786663433)) (node (lf 1153027620231151792) (lf 7674584201973245181964) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1810635)) (node (node (lf 13624270987) (lf 3178841) (lf 13624270987) (lf 13624270987)) (node (lf 131404458762415) (lf 1008889885857480728) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912455614601) (lf 1153056754604359702) (lf 114912455614601) (lf 114912455614601)) (lf 1925315)) (node (node (lf 30238650343447) (lf 13087801408) (lf 30238650343447) (lf 30238650343447)) (node (lf 103916265447573) (lf 918828887084204072) (lf 103916265447573) (lf 103916265447573)) (node (lf 100948774286038799349235726) (lf 1108013062823002150) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1067481769849749676)) (node (node (lf 253979) (lf 918844288233209928) (lf 253979) (lf 253979)) (node (lf 106115288719513) (lf 1044913188002447368) (lf 106115288719513) (lf 106115288719513)) (node (lf 103367511432038939215052822) (lf 9002902928456405270596) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 114852565098911132447113276))) (node (node (node (lf 13221666949) (lf 3309881) (lf 13221666949) (lf 13221666949)) (node (lf 15771984011) (lf 117659824472116) (lf 15771984011) (lf 15771984011)) (node (lf 97926681079912863791333380) (lf 1044926382544830478) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1810645)) (node (node (lf 1171471) (lf 3309923) (lf 1171471) (lf 1171471)) (node (lf 3288719405) (lf 7527136356769936703512) (lf 3288719405) (lf 3288719405)) (node (lf 8560226109437932765320) (lf 9076590807967389319204) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15906676933)) (node (node (lf 118207768879239) (lf 15033172035) (lf 118207768879239) (lf 118207768879239)) (node (lf 65424767508519) (lf 7084360466799689891884) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159329734856) (lf 8707755012281399296048) (lf 123159329734856) (lf 123159329734856)) (lf 1657385143260282928)) (node (node (lf 999903581552427150) (lf 123153624596547) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1007667) (lf 8781388844198808289288) (lf 1007667) (lf 1007667)) (node (lf 8191327264458147414166) (lf 9002947965552190685254) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3260675))) (node (node (node (lf 13355786375) (lf 3293509) (lf 13355786375) (lf 13355786375)) (node (lf 95119232770189) (lf 123158187999296) (lf 95119232770189) (lf 95119232770189)) (node (lf 47834058006599) (lf 6494001592850987663380) (lf 47834058006599) (lf 47834058006599)) (lf 6510338137)) (node (node (lf 783713206178758790) (lf 3539321) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1466419) (lf 86869740421150) (lf 1466419) (lf 1466419)) (node (lf 59928820162573) (lf 9076734923155465437220) (lf 59928820162573) (lf 59928820162573)) (lf 16577847527)) (node (node (lf 1677910037) (lf 963853888912908312) (lf 1677910037) (lf 1677910037)) (node (lf 135801968418983) (lf 8264961099116549947444) (lf 135801968418983) (lf 135801968418983)) (node (lf 48933972254741) (lf 7674728341350577111096) (lf 48933972254741) (lf 48933972254741)) (lf 7852433461)) (node (node (lf 1351717) (lf 94568603549726) (lf 1351717) (lf 1351717)) (node (lf 12953559221) (lf 7231952413996934955016) (lf 12953559221) (lf 12953559221)) (node (lf 53332287332377) (lf 140753059315792) (lf 53332287332377) (lf 53332287332377)) (lf 3178765)))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 1138823) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 15033172008) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819226783) (lf 8707836055084459556872) (lf 12819226783) (lf 12819226783)) (node (lf 1008925627905540248) (lf 1153056760375722092) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 83572078723204) (lf 3244369) (lf 83572078723204) (lf 83572078723204)) (node (lf 61026049777679) (lf 123159664394326) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933166964745) (lf 7305739397988488773654) (lf 48933166964745) (lf 48933166964745)) (lf 843811)) (node (node (lf 12147925139) (lf 11544059948) (lf 12147925139) (lf 12147925139)) (node (lf 93089501971846011145191444) (lf 864777998195752990) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8117504253868195217548) (lf 7969822193439333613606) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1941613)) (node (node (lf 101715094462601) (lf 864790088998453300) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953542185) (lf 8265105231896812109908) (lf 35737953542185) (lf 35737953542185)) (node (lf 9003002017000365523092) (lf 1071984267011932216) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7986683961))) (node (node (node (lf 4630618117) (lf 3244337) (lf 4630618117) (lf 4630618117)) (node (lf 31338833158153) (lf 109962840309806) (lf 31338833158153) (lf 31338833158153)) (node (lf 581699) (lf 7231952416195958210572) (lf 581699) (lf 581699)) (lf 122060556353738)) (node (node (lf 42334217674763) (lf 3391835) (lf 42334217674763) (lf 42334217674763)) (node (lf 131403384971407) (lf 7822194189957278826520) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311039013061) (lf 7969741127546529169444) (lf 119311039013061) (lf 119311039013061)) (lf 8929278100447367282850)) (node (node (lf 47832447049751) (lf 13423370312) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702591025301) (lf 864790088797028392) (lf 134702591025301) (lf 134702591025301)) (node (lf 1712209) (lf 7231952435987167510576) (lf 1712209) (lf 1712209)) (lf 7449731119)) (node (node (lf 14765162636) (lf 109959484866627) (lf 14765162636) (lf 14765162636)) (node (lf 864792845495992472) (lf 1044916486537379848) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 122610110881991) (lf 9002947964452679057476) (lf 122610110881991) (lf 122610110881991)) (lf 16577847519))) (node (node (node (lf 1006706695) (lf 3522875) (lf 1006706695) (lf 1006706695)) (node (lf 26941055082509) (lf 109963377180726) (lf 26941055082509) (lf 26941055082509)) (node (lf 125907840344261) (lf 1044936278149627918) (lf 125907840344261) (lf 125907840344261)) (lf 6510338127)) (node (node (lf 43433863667727) (lf 3408241) (lf 43433863667727) (lf 43433863667727)) (node (lf 35737416605737) (lf 7822338305145354944536) (lf 35737416605737) (lf 35737416605737)) (node (lf 1663051) (lf 1044936279626022948) (lf 1663051) (lf 1663051)) (lf 15369543845)) (node (node (lf 118209782145171) (lf 1597564) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104703966975552176150) (lf 7379562415175108132908) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123159329734856) (lf 8707800048277673082928) (lf 123159329734856) (lf 123159329734856)) (lf 7986913395)) (node (node (lf 6510092313) (lf 95667712540696) (lf 6510092313) (lf 6510092313)) (node (lf 1548459) (lf 7969741112153366380552) (lf 1548459) (lf 1548459)) (node (lf 9076798001593970114710) (lf 1153040265150922822) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3350935))) (node (node (node (lf 11208417415) (lf 3227975) (lf 11208417415) (lf 11208417415)) (node (lf 130304007577765) (lf 116561655005256) (lf 130304007577765) (lf 130304007577765)) (node (lf 98531217821732469624815622) (lf 9002839851673342902292) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 141302345490649)) (node (node (lf 10134659219) (lf 3391869) (lf 10134659219) (lf 10134659219)) (node (lf 7717969971) (lf 7822194193255813709854) (lf 7717969971) (lf 7717969971)) (node (lf 100344827939109294114947084) (lf 1062977066414997540) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16577781927)) (node (node (lf 1677910025) (lf 810734798842003486) (lf 1677910025) (lf 1677910025)) (node (lf 135801968320663) (lf 7822284277342989189172) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762089264516544363790356) (lf 9002893914660080746552) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 134706416484532)) (node (node (lf 88253503491431971867082756) (lf 105563719991326) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1548469) (lf 1044936277746974728) (lf 1548469) (lf 1548469)) (node (lf 6510288921) (lf 1153055658985029712) (lf 6510288921) (lf 6510288921)) (lf 3162383))))) (node (node (node (node (node (lf 90117) (lf 3293461) (lf 90117) (lf 90117)) (node (lf 810742502000967812) (lf 117658348077086) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4362592287) (lf 7969876220142187741192) (lf 4362592287) (lf 4362592287)) (node (lf 119311441764505) (lf 9003074076237361938520) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 22541666164741) (lf 3424585) (lf 22541666164741) (lf 22541666164741)) (node (lf 130303739076749) (lf 116561923440716) (lf 130303739076749) (lf 130303739076749)) (node (lf 1035945575462789314) (lf 9002983966861419020308) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 141302345441489)) (node (node (lf 14161436819) (lf 3539325) (lf 14161436819) (lf 14161436819)) (node (lf 16308953267) (lf 7822203200455068467230) (lf 16308953267) (lf 16308953267)) (node (lf 130305886871749) (lf 6789194543922755797030) (lf 130305886871749) (lf 130305886871749)) (lf 128108541542600)) (node (node (lf 3825410069) (lf 94568939094056) (lf 3825410069) (lf 3825410069)) (node (lf 9076653869361651826838) (lf 7822284278442500816950) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 117112149942421) (lf 9002902921859335503928) (lf 117112149942421) (lf 117112149942421)) (lf 7986896983))) (node (node (node (lf 1335435) (lf 3326247) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 105564659515436) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 11806208975238779568176) (lf 1108013060809736200) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 761883)) (node (node (lf 109961364447364) (lf 3473749) (lf 109961364447364) (lf 109961364447364)) (node (lf 97318524510375) (lf 7822131139562495524888) (lf 97318524510375) (lf 97318524510375)) (node (lf 12101460473106039095364) (lf 1153022669743390742) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 1876163)) (node (node (lf 99516071190661) (lf 12080930868) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593222676) (lf 7896161313535881281566) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 61028331806791) (lf 1044942876830105638) (lf 61028331806791) (lf 61028331806791)) (lf 8389500973)) (node (node (lf 119309428007061) (lf 918839882200670272) (lf 119309428007061) (lf 119309428007061)) (node (lf 3825639449) (lf 1108015258624950299) (lf 3825639449) (lf 3825639449)) (node (lf 65426915254295) (lf 9076861034940148318264) (lf 65426915254295) (lf 65426915254295)) (lf 206716105588792))) (node (node (node (lf 10000343173) (lf 3522869) (lf 10000343173) (lf 10000343173)) (node (lf 3154468875) (lf 11677958190) (lf 3154468875) (lf 3154468875)) (node (lf 1663171) (lf 1062977064804384780) (lf 1663171) (lf 1663171)) (lf 6241820749)) (node (node (lf 13758472331) (lf 3375457) (lf 13758472331) (lf 13758472331)) (node (lf 8781442908838841073806) (lf 7527082313574408159256) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128106595131529) (lf 7305703376888051138596) (lf 128106595131529) (lf 128106595131529)) (lf 7852564517)) (node (node (lf 87421443301523) (lf 1597518) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857885867424759972) (lf 1008906378532012072) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510223439) (lf 8707691961886615994416) (lf 6510223439) (lf 6510223439)) (lf 131407344877742)) (node (node (lf 2080563215) (lf 1008918473160097859) (lf 2080563215) (lf 2080563215)) (node (lf 499763) (lf 6125057697579801018376) (lf 499763) (lf 499763)) (node (lf 135804116164807) (lf 1099005865581510724) (lf 135804116164807) (lf 135804116164807)) (lf 135255903944894))) (node (node (node (lf 4764852231) (lf 3473729) (lf 4764852231) (lf 4764852231)) (node (lf 90673421184014633310388236) (lf 123157516910646) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 117111747289221) (lf 1153035863346249742) (lf 117111747289221) (lf 117111747289221)) (lf 15101321431)) (node (node (lf 96217938911371) (lf 3309943) (lf 96217938911371) (lf 96217938911371)) (node (lf 106114751783085) (lf 7896161310237346398232) (lf 106114751783085) (lf 106114751783085)) (node (lf 13758980235) (lf 7674737337554715590692) (lf 13758980235) (lf 13758980235)) (lf 7986798663)) (node (node (lf 6715326495144419672198) (lf 819738699561877528) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015777091751) (lf 1008900882853265452) (lf 105015777091751) (lf 105015777091751)) (node (lf 16309199059) (lf 1071984266475061296) (lf 16309199059) (lf 16309199059)) (lf 16577880275)) (node (node (lf 303139) (lf 112160387203096) (lf 303139) (lf 303139)) (node (lf 1548349) (lf 7231916385199915925512) (lf 1548349) (lf 1548349)) (node (lf 53332287348809) (lf 1044953874765119568) (lf 53332287348809) (lf 53332287348809)) (lf 3383707)))) (node (node (node (node (lf 155659) (lf 3522847) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 11677319208) (lf 1368103) (lf 1368103)) (node (lf 12953575607) (lf 1044943974328483848) (lf 12953575607) (lf 12953575607)) (node (lf 123709622493385) (lf 1099008067020685420) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 9740205143286557491204) (lf 3457357) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8707709976289488486540) (lf 14227767374) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1035945575395639430) (lf 6493992586751244533782) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1153045214564942032)) (node (node (lf 10182836929063844724740) (lf 13087473688) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 64325255864371) (lf 7896017198347805163550) (lf 64325255864371) (lf 64325255864371)) (node (lf 130306155323589) (lf 7969786164642314584102) (lf 130306155323589) (lf 130306155323589)) (lf 7449976939)) (node (node (lf 3825410057) (lf 918841537910636588) (lf 3825410057) (lf 3825410057)) (node (lf 31339772813337) (lf 900825486912454720) (lf 31339772813337) (lf 31339772813337)) (node (lf 134705007206597) (lf 8707800052675719594040) (lf 134705007206597) (lf 134705007206597)) (lf 16577880247))) (node (node (node (lf 1089541) (lf 3457325) (lf 1089541) (lf 1089541)) (node (lf 31338833174565) (lf 116559775957036) (lf 31338833174565) (lf 31338833174565)) (node (lf 141300197695665) (lf 1153051256106614792) (lf 141300197695665) (lf 141300197695665)) (lf 104576584825608356753915930)) (node (node (lf 11476770955) (lf 3424599) (lf 11476770955) (lf 11476770955)) (node (lf 97318524477583) (lf 810731499300388888) (lf 97318524477583) (lf 97318524477583)) (node (lf 110514274869385) (lf 1044953870872805398) (lf 110514274869385) (lf 110514274869385)) (lf 1892547)) (node (node (lf 14295670933) (lf 12885426211) (lf 14295670933) (lf 14295670933)) (node (lf 99517816152213) (lf 1008893186271871006) (lf 99517816152213) (lf 99517816152213)) (node (lf 61029271330887) (lf 1044953871946547238) (lf 61029271330887) (lf 61029271330887)) (lf 130307497500845)) (node (node (lf 972878684850667668) (lf 105564056027200) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 94298575369917379513745432) (lf 6124958618387998687240) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 103366625961301253300994070) (lf 7969885260326791331908) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 14020088513050675347516))) (node (node (node (lf 11074117765) (lf 3473719) (lf 11074117765) (lf 11074117765)) (node (lf 15772000427) (lf 112162266251316) (lf 15772000427) (lf 15772000427)) (node (lf 55531042086981) (lf 7674584203072756809742) (lf 55531042086981) (lf 55531042086981)) (lf 15101305037)) (node (node (lf 112711552835717) (lf 3490145) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450033) (lf 810731504132325400) (lf 1450033) (lf 1450033)) (node (lf 128107668906121) (lf 8707655926492527198244) (lf 128107668906121) (lf 128107668906121)) (lf 15638241477)) (node (node (lf 100615985504407) (lf 14362001443) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857885867424645268) (lf 116556554731560) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12396644407632502292552) (lf 1044942877501194288) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 7315529777)) (node (node (lf 122056462221454) (lf 963886874261880899) (lf 122056462221454) (lf 122056462221454)) (node (lf 516147) (lf 7969732104954111623176) (lf 516147) (lf 516147)) (node (lf 122609976533143) (lf 1153051260133146692) (lf 122609976533143) (lf 122609976533143)) (lf 3195139))) (node (node (node (lf 9597689991) (lf 3195205) (lf 9597689991) (lf 9597689991)) (node (lf 97318390292645) (lf 12885540928) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412670170696942895236) (lf 7969669061156398088212) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 14967038111)) (node (node (lf 95667109314694) (lf 3449251) (lf 95667109314694) (lf 95667109314694)) (node (lf 105564995961004) (lf 810734797835272222) (lf 105564995961004) (lf 105564995961004)) (node (lf 59928551710789) (lf 8707800041680603316260) (lf 59928551710789) (lf 59928551710789)) (lf 16577798375)) (node (node (lf 7896026205551489900678) (lf 918817891968114712) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802102669479) (lf 810743598760230958) (lf 135802102669479) (lf 135802102669479)) (node (lf 1744981) (lf 9003074054247129382960) (lf 1744981) (lf 1744981)) (lf 7852679221)) (node (node (lf 1368227) (lf 123155503644696) (lf 1368227) (lf 1368227)) (node (lf 4094074925) (lf 1044931879700398088) (lf 4094074925) (lf 4094074925)) (node (lf 48934106505241) (lf 1071984268622544976) (lf 48934106505241) (lf 48934106505241)) (lf 3260681)))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 13690830888) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819292335) (lf 8707800026287440527368) (lf 12819292335) (lf 12819292335)) (node (lf 1008925627905638600) (lf 9076870070726705397868) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 9740205152083657170948) (lf 3457359) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 26941189316623) (lf 117661971955796) (lf 26941189316623) (lf 26941189316623)) (node (lf 40136939708425) (lf 7305703369191469744150) (lf 40136939708425) (lf 40136939708425)) (lf 942181)) (node (node (lf 10268876947) (lf 13087522846) (lf 10268876947) (lf 10268876947)) (node (lf 64325255864357) (lf 8264961087021922041886) (lf 64325255864357) (lf 64325255864357)) (node (lf 121509793800333) (lf 7231952430489609371686) (lf 121509793800333) (lf 121509793800333)) (lf 16040943787)) (node (node (lf 84122774184073) (lf 107213927448620) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339772715033) (lf 8265096220299510841420) (lf 31339772715033) (lf 31339772715033)) (node (lf 8117540287063797563540) (lf 9002983986652628320312) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1112522164304265398))) (node (node (node (lf 4630585349) (lf 3457327) (lf 4630585349) (lf 4630585349)) (node (lf 31338833174537) (lf 98967723868206) (lf 31338833174537) (lf 31338833174537)) (node (lf 1153027620231119024) (lf 1044926382410612748) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1827027)) (node (node (lf 13624500363) (lf 3211609) (lf 13624500363) (lf 13624500363)) (node (lf 131403519221903) (lf 83571205537816) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107668906183) (lf 6494001601647080685604) (lf 128107668906183) (lf 128107668906183)) (lf 1925283)) (node (node (lf 47830836387863) (lf 13422362659) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702859493557) (lf 1008900880973791272) (lf 134702859493557) (lf 134702859493557)) (node (lf 100949364581849158054887438) (lf 140753058971686) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 130307833036972)) (node (node (lf 12684796045) (lf 109956397858883) (lf 12684796045) (lf 12684796045)) (node (lf 106115288703129) (lf 5534689829625983565832) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311441748167) (lf 1153030369411907652) (lf 119311441748167) (lf 119311441748167)) (lf 17249001711))) (node (node (node (lf 13221798021) (lf 3359035) (lf 13221798021) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 123157382692916) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681115941660810297348) (lf 6789194530728616263694) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1810637)) (node (node (lf 25840603750411) (lf 3342691) (lf 25840603750411) (lf 25840603750411)) (node (lf 35737416622121) (lf 864774696573861912) (lf 35737416622121) (lf 35737416622121)) (node (lf 8560262138234951729288) (lf 1153018272636338212) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906676901)) (node (node (lf 118209782161559) (lf 15033983072) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424633258023) (lf 7379508371979579588652) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027423944) (lf 9076689893756261417008) (lf 14027423944) (lf 14027423944)) (lf 202317522141232)) (node (node (lf 4362330137) (lf 86871619387416) (lf 4362330137) (lf 4362330137)) (node (lf 94905178124558540946620442) (lf 6494001586253917896712) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9076798002144061571222) (lf 1044953874094030918) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3293443))) (node (node (node (lf 10134610055) (lf 3342661) (lf 10134610055) (lf 10134610055)) (node (lf 130303739125925) (lf 12885917760) (lf 130303739125925) (lf 130303739125925)) (node (lf 98531217821735768226848834) (lf 8707655917696434176020) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 6510288977)) (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 6641602572536254922782) (lf 3691421747) (lf 3691421747)) (node (lf 59928551661581) (lf 1153035864822644772) (lf 59928551661581) (lf 59928551661581)) (lf 16040911047)) (node (node (lf 13745439023113) (lf 1008889885857701912) (lf 13745439023113) (lf 13745439023113)) (node (lf 135801968418967) (lf 7379562419573154644020) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327403610133) (lf 7969876246530466807864) (lf 64327403610133) (lf 64327403610133)) (lf 68727329169461)) (node (node (lf 29140078370853) (lf 95668115193886) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559213) (lf 7305739390291907379208) (lf 12953559213) (lf 12953559213)) (node (lf 5973385289) (lf 9003074071839315427408) (lf 5973385289) (lf 5973385289)) (lf 3195149)))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 1204359) (lf 1204359)) (node (lf 100617059360903) (lf 1015848) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564847) (lf 9002983960264349253640) (lf 1564847) (lf 1564847)) (lf 1008925627771322520)) (node (node (lf 900803497552822404) (lf 3342673) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 91277957943850287122169894) (lf 14362312790) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933703852101) (lf 7969822184643240591382) (lf 48933703852101) (lf 48933703852101)) (lf 106994141370981130044981282)) (node (node (lf 14295408787) (lf 11543273516) (lf 14295408787) (lf 14295408787)) (node (lf 93091568025198314593337380) (lf 918821190637289502) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707800064226900869260) (lf 1044936279760240678) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7315742797)) (node (node (lf 119307280507017) (lf 900818886352986164) (lf 119307280507017) (lf 119307280507017)) (node (lf 35737953542169) (lf 1008922873085821012) (lf 35737953542169) (lf 35737953542169)) (node (lf 9003002018649834291348) (lf 1099005864776204344) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 7852466233))) (node (node (node (lf 2483200005) (lf 3309873) (lf 2483200005) (lf 2483200005)) (node (lf 31339370061833) (lf 112161863598126) (lf 31339370061833) (lf 31339370061833)) (node (lf 614467) (lf 7674674273965792755724) (lf 614467) (lf 614467)) (lf 1810525)) (node (node (lf 1206988890263601156) (lf 3440987) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 131404458746023) (lf 774702707113295896) (lf 131404458746023) (lf 131404458746023)) (node (lf 128107132035269) (lf 1044926384021225508) (lf 128107132035269) (lf 128107132035269)) (lf 1876069)) (node (node (lf 84022336846697872777953286) (lf 13691543628) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103915996881045) (lf 954862082686615592) (lf 103915996881045) (lf 103915996881045)) (node (lf 44535523156041) (lf 7305739412282139934768) (lf 44535523156041) (lf 44535523156041)) (lf 61030076637231)) (node (node (lf 14765490324) (lf 109964250021960) (lf 14765490324) (lf 14765490324)) (node (lf 101717040857240) (lf 8707529810309797806088) (lf 101717040857240) (lf 101717040857240)) (node (lf 135804653084887) (lf 1044953873959813188) (lf 135804653084887) (lf 135804653084887)) (lf 140753999085790))) (node (node (node (lf 1543577607) (lf 3350935) (lf 1543577607) (lf 1543577607)) (node (lf 59926672416805) (lf 112162400469046) (lf 59926672416805) (lf 59926672416805)) (node (lf 112713432342661) (lf 8781478919489890746382) (lf 112713432342661) (lf 112713432342661)) (lf 6510338079)) (node (node (lf 9961448981879698046982) (lf 3441009) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 3288703017) (lf 918817895189413912) (lf 3288703017) (lf 3288703017)) (node (lf 5302231115) (lf 8707691955289546227748) (lf 5302231115) (lf 5302231115)) (lf 9003074085041038983332)) (node (node (lf 100615985488007) (lf 711652308504789016) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104730989123407757334) (lf 864785691690139692) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728595) (lf 1044953872617635888) (lf 1728595) (lf 1728595)) (lf 7852679251)) (node (node (lf 158333969612824) (lf 98966247473176) (lf 158333969612824) (lf 158333969612824)) (node (lf 1564851) (lf 1044926382142177288) (lf 1564851) (lf 1564851)) (node (lf 1777753) (lf 1062977068696698950) (lf 1777753) (lf 1777753)) (lf 3416479))) (node (node (node (lf 13355901063) (lf 3260743) (lf 13355901063) (lf 13355901063)) (node (lf 103915728511117) (lf 117661166649416) (lf 103915728511117) (lf 103915728511117)) (node (lf 127008023060679) (lf 1044943975133790228) (lf 127008023060679) (lf 127008023060679)) (lf 141302345490641)) (node (node (lf 12013707411) (lf 3416479) (lf 12013707411) (lf 12013707411)) (node (lf 12282405043) (lf 7895981169550786134046) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939107644646129676) (lf 1108013062688784420) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 15503777959)) (node (node (lf 5972893719) (lf 864777994370547742) (lf 5972893719) (lf 5972893719)) (node (lf 7010591510958326464662) (lf 864790092823658548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632852) (lf 7674737348549831868472) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1103514964915290292)) (node (node (lf 88255274378863047984037892) (lf 109961766567966) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548461) (lf 8707691939896383438856) (lf 1548461) (lf 1548461)) (node (lf 5973286937) (lf 1062977069904658520) (lf 5973286937) (lf 5973286937)) (lf 3244303))))) (node (node (node (node (node (lf 155653) (lf 3162391) (lf 155653) (lf 155653)) (node (lf 1026919682631049378) (lf 123155906297886) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4228309039) (lf 1044942874816839688) (lf 4228309039) (lf 4228309039)) (node (lf 123709622509769) (lf 9076861052532334362712) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 40134925950981) (lf 3457353) (lf 40134925950981) (lf 40134925950981)) (node (lf 6936768500368374268044) (lf 117661435084876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 963880284776317062) (lf 1062977065341255700) (lf 963880284776317062) (lf 963880284776317062)) (lf 9445746397716005191888)) (node (node (lf 945853788350218387) (lf 3383707) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 8929043885775664726162) (lf 8264925058224903012382) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 112713566560397) (lf 7231916401692590342182) (lf 112713566560397) (lf 112713566560397)) (lf 15638249672)) (node (node (lf 5972893717) (lf 810742495423397932) (lf 5972893717) (lf 5972893717)) (node (lf 9076653868811560468630) (lf 8265006136212335362102) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510599237781) (lf 9076689898154307928120) (lf 121510599237781) (lf 121510599237781)) (lf 7986667575))) (node (node (node (lf 1597579) (lf 3457321) (lf 1597579) (lf 1597579)) (node (lf 1035927981061849222) (lf 109962706092076) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115691389105) (lf 140753058725896) (lf 106115691389105) (lf 106115691389105)) (lf 778323)) (node (node (lf 1138699) (lf 3539285) (lf 1138699) (lf 1138699)) (node (lf 97318524510351) (lf 8264852997332330070040) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912455614661) (lf 8707745990788493377558) (lf 114912455614661) (lf 114912455614661)) (lf 1876131)) (node (node (lf 117110136316053) (lf 12080144436) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973740197) (lf 954849990743326750) (lf 101716973740197) (lf 101716973740197)) (node (lf 44535523106831) (lf 1044943976341749798) (lf 44535523106831) (lf 44535523106831)) (lf 7315497005)) (node (node (lf 119309428007049) (lf 105558351306816) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362543145) (lf 1108015258960576620) (lf 4362543145) (lf 4362543145)) (node (lf 65426781003847) (lf 1153051259327840312) (lf 65426781003847) (lf 65426781003847)) (lf 206715971371064))) (node (node (node (lf 11074084997) (lf 3359031) (lf 11074084997) (lf 11074084997)) (node (lf 7181033515) (lf 100067638165556) (lf 7181033515) (lf 7181033515)) (node (lf 1728707) (lf 9076861010750892507148) (lf 1728707) (lf 1728707)) (lf 8389369941)) (node (node (lf 112711552835723) (lf 3408225) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959783715651726) (lf 810731501045317656) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107668971721) (lf 7674638258362913259556) (lf 128107668971721) (lf 128107668971721)) (lf 6778560549)) (node (node (lf 100615582834835) (lf 14228414548) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857885867424759956) (lf 900825483422728232) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5436448841) (lf 8781478938181588418608) (lf 5436448841) (lf 5436448841)) (lf 7449976913)) (node (node (lf 86441664369572064459407374) (lf 112158508154947) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 499755) (lf 6493992579054663139336) (lf 499755) (lf 499755)) (node (lf 118211661586583) (lf 140753059217476) (lf 118211661586583) (lf 118211661586583)) (lf 17248821441))) (node (node (node (lf 2617434119) (lf 3522881) (lf 2617434119) (lf 2617434119)) (node (lf 90673421238059478307651596) (lf 12214829110) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8412670172896167502018) (lf 1044953870335934478) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1843423)) (node (node (lf 96217938911367) (lf 3375481) (lf 96217938911367) (lf 96217938911367)) (node (lf 105564995961004) (lf 8265096191712208519192) (lf 105564995961004) (lf 105564995961004)) (node (lf 15772246155) (lf 1044943976207532068) (lf 15772246155) (lf 15772246155)) (lf 7986798631)) (node (node (lf 7895918115861830975622) (lf 864774695835664408) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015777091735) (lf 6715425586424339398702) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916691) (lf 1099005864239333424) (lf 14295916691) (lf 14295916691)) (lf 16577880243)) (node (node (lf 319523) (lf 10201186328) (lf 319523) (lf 319523)) (node (lf 4362575925) (lf 7305703361494888349704) (lf 4362575925) (lf 4362575925)) (node (lf 6510288983) (lf 8707836094666878156880) (lf 6510288983) (lf 6510288983)) (lf 3178761)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244321) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 12214255656) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575599) (lf 8707754990291166740488) (lf 12953575599) (lf 12953575599)) (node (lf 123709622493337) (lf 1108015266275442796) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 9740205152082650513412) (lf 3490125) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8707709974640019669132) (lf 14362001486) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1646665) (lf 7674584207470803320854) (lf 1646665) (lf 1646665)) (lf 1153045214564909264)) (node (node (lf 10182981044251920580612) (lf 10603487262) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 29140480991253) (lf 8264952079822667284510) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912724033677) (lf 1044931881713664038) (lf 114912724033677) (lf 114912724033677)) (lf 16040960235)) (node (node (lf 5972893705) (lf 94563235029036) (lf 5972893705) (lf 5972893705)) (node (lf 3825655861) (lf 105561438404672) (lf 3825655861) (lf 3825655861)) (node (lf 121510330671253) (lf 9002947957855609290808) (lf 121510330671253) (lf 121510330671253)) (lf 16577781975))) (node (node (node (lf 872488965) (lf 3522861) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 117659287601196) (lf 22542605918217) (lf 22542605918217)) (node (lf 869299194305118384) (lf 6493992581253686394892) (lf 869299194305118384) (lf 869299194305118384)) (lf 1827037)) (node (node (lf 13624254603) (lf 3473751) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221927) (lf 864774695634141208) (lf 131403519221927) (lf 131403519221927)) (node (lf 119311039013063) (lf 1062977065475473430) (lf 119311039013063) (lf 119311039013063)) (lf 1892515)) (node (node (lf 7822230218758660702340) (lf 12886237248) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322573461) (lf 864785690750451752) (lf 134702322573461) (lf 134702322573461)) (node (lf 61028197523471) (lf 9002983976757023670310) (lf 61028197523471) (lf 61028197523471)) (lf 130307833233612)) (node (node (lf 972878684850667656) (lf 105561438314560) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288719541) (lf 6493893499862860808200) (lf 106115288719541) (lf 106115288719541)) (node (lf 103367511432038939215151126) (lf 1044943978355015748) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 14020088513050675216444))) (node (node (node (lf 13221601413) (lf 3506487) (lf 13221601413) (lf 13221601413)) (node (lf 11745452171) (lf 12080234548) (lf 11745452171) (lf 11745452171)) (node (lf 97926681115943860034904130) (lf 1044925283033186318) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 1843421)) (node (node (lf 13758734477) (lf 3514795) (lf 13758734477) (lf 13758734477)) (node (lf 26941189365801) (lf 7084369463003828371480) (lf 26941189365801) (lf 26941189365801)) (node (lf 8560262142083443769540) (lf 8781442902787499622436) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15638241445)) (node (node (lf 118208171548823) (lf 14362001475) (lf 118208171548823) (lf 118208171548823)) (node (lf 1499191) (lf 123153624596520) (lf 1499191) (lf 1499191)) (node (lf 123709085556937) (lf 7969885249331675054128) (lf 123709085556937) (lf 123709085556937)) (lf 202317522370640)) (node (node (lf 122058542669974) (lf 116556554731587) (lf 122058542669974) (lf 122058542669974)) (node (lf 516139) (lf 1044925282630533128) (lf 516139) (lf 516139)) (node (lf 135804116066455) (lf 1044949476047454278) (lf 135804116066455) (lf 135804116066455)) (lf 3219847))) (node (node (node (lf 10134560903) (lf 3227973) (lf 10134560903) (lf 10134560903)) (node (lf 97318390292621) (lf 116561118134336) (lf 97318390292621) (lf 97318390292621)) (node (lf 8412670172895966150788) (lf 6493992585651732906004) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1826975)) (node (node (lf 95668115988618) (lf 3473785) (lf 95668115988618) (lf 95668115988618)) (node (lf 12886352046) (lf 819741997224230942) (lf 12886352046) (lf 12886352046)) (node (lf 59928820162629) (lf 8781587017975575740452) (lf 59928820162629) (lf 59928820162629)) (lf 15638257863)) (node (node (lf 7896026205551422750854) (lf 83568118751256) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669463) (lf 954858786836348974) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327135158341) (lf 9076861030542101807152) (lf 64327135158341) (lf 64327135158341)) (lf 8389566549)) (node (node (lf 1400995) (lf 10201563160) (lf 1400995) (lf 1400995)) (node (lf 8389107765) (lf 8707655911099364409352) (lf 8389107765) (lf 8389107765)) (node (lf 5973401625) (lf 1099005866386817104) (lf 5973401625) (lf 5973401625)) (lf 3293449)))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 14227767336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819292319) (lf 9002947931467330224136) (lf 12819292319) (lf 12819292319)) (node (lf 1008925627905638552) (lf 9076897092324469669996) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 110511187370119) (lf 3539279) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026184060967) (lf 123159530176596) (lf 61026184060967) (lf 61026184060967)) (node (lf 48933703852103) (lf 7969786155846221561878) (lf 48933703852103) (lf 48933703852103)) (lf 827459)) (node (node (lf 99516071190675) (lf 1335336) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864341) (lf 7527136360068471586846) (lf 64325255864341) (lf 64325255864341)) (node (lf 130305886822541) (lf 7305739406784581795878) (lf 130305886822541) (lf 130305886822541)) (lf 15772246187)) (node (node (lf 101715094462613) (lf 864786790463569966) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825655849) (lf 954875279510765644) (lf 3825655849) (lf 3825655849)) (node (lf 9003002018649834406036) (lf 9076770962947600744504) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7986913369))) (node (node (node (lf 1409392645) (lf 3522863) (lf 1409392645) (lf 1409392645)) (node (lf 31339370061861) (lf 100067235512366) (lf 31339370061861) (lf 31339370061861)) (node (lf 1153027620096901296) (lf 6789194529629104635916) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 1827019)) (node (node (lf 909820592747806859) (lf 3277145) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 96218744414351) (lf 7379472332187444281368) (lf 96218744414351) (lf 96218744414351)) (node (lf 119310502125705) (lf 6789149506826970382372) (lf 119310502125705) (lf 119310502125705)) (lf 1990851)) (node (node (lf 47832447000599) (lf 13423108168) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973625493) (lf 94566321848360) (lf 101716973625493) (lf 101716973625493)) (node (lf 100949364644900102929465358) (lf 9076861025044543668262) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 130307430383788)) (node (node (lf 14832279693) (lf 954873077803057219) (lf 14832279693) (lf 14832279693)) (node (lf 864792845495992472) (lf 6789068426640514777096) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804250415315) (lf 1044949475913236548) (lf 135804250415315) (lf 135804250415315)) (lf 17248936159))) (node (node (node (lf 7231862348606289805445) (lf 3391803) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1417261) (lf 12080611380) (lf 1417261) (lf 1417261)) (node (lf 97926681115943859833552900) (lf 1044931880103051278) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1826911)) (node (node (lf 43432789794827) (lf 3285391) (lf 43432789794827) (lf 43432789794827)) (node (lf 3288719401) (lf 8265006119719660945432) (lf 3288719401) (lf 3288719401)) (node (lf 8560262142083443769480) (lf 7674674287159932289060) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16443547845)) (node (node (lf 100615985488019) (lf 1335420) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424633159703) (lf 7527082324569524437036) (lf 65424633159703) (lf 65424633159703)) (node (lf 15034097868) (lf 7969930285327948841008) (lf 15034097868) (lf 15034097868)) (lf 202317387923504)) (node (node (lf 6509813785) (lf 10200875032) (lf 6509813785) (lf 6509813785)) (node (lf 1564861) (lf 6789149491433807593480) (lf 1564861) (lf 1564861)) (node (lf 9076770979996205891734) (lf 8707836089169320017990) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3318163))) (node (node (node (lf 11208351879) (lf 3162439) (lf 11208351879) (lf 11208351879)) (node (lf 103915728511141) (lf 112163608428616) (lf 103915728511141) (lf 103915728511141)) (node (lf 98530627489893313900199942) (lf 7969822183543728963604) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 12986944728738600517712)) (node (node (lf 3422740499) (lf 3219847) (lf 3422740499) (lf 3422740499)) (node (lf 3557187603) (lf 7084324430306089467934) (lf 3557187603) (lf 3557187603)) (node (lf 100344827939109294114947140) (lf 1044953871812329508) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16040911015)) (node (node (lf 31337759301653) (lf 83571205759000) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015642742935) (lf 7527136372163099492404) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327135043605) (lf 1044942878038065208) (lf 64327135043605) (lf 64327135043605)) (lf 134706416615636)) (node (node (lf 29139809902597) (lf 98966650126366) (lf 29139809902597) (lf 29139809902597)) (node (lf 1581245) (lf 7674674271766769500168) (lf 1581245) (lf 1581245)) (node (lf 5973385241) (lf 9076861048134287851600) (lf 5973385241) (lf 5973385241)) (lf 3244301)))) (node (node (node (node (lf 1335431) (lf 3227943) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 95669054717996) (lf 127005875364007) (lf 127005875364007)) (node (lf 1564831) (lf 1062977064535949320) (lf 1564831) (lf 1564831)) (lf 778333)) (node (node (lf 109960357789828) (lf 3375445) (lf 109960357789828) (lf 109960357789828)) (node (lf 91277957880799342247591950) (lf 15033401440) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 44535120437257) (lf 1044936278686498838) (lf 44535120437257) (lf 44535120437257)) (lf 1892581)) (node (node (lf 10268876933) (lf 13087637548) (lf 10268876933) (lf 10268876933)) (node (lf 93091568025198314593337364) (lf 7822338308443889827870) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854109071898132620) (lf 8707691956389057855526) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7315742765)) (node (node (lf 119309428007063) (lf 918833285130903604) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362543157) (lf 1062946276330831899) (lf 4362543157) (lf 4362543157)) (node (lf 1761367) (lf 1108013064030961720) (lf 1761367) (lf 1761367)) (lf 206716105818200))) (node (node (node (lf 4630683653) (lf 3391797) (lf 4630683653) (lf 4630683653)) (node (lf 10920724715757726105608) (lf 116559910174766) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 680003) (lf 7969822179145682452492) (lf 680003) (lf 680003)) (lf 6510321749)) (node (node (lf 1207006482449645572) (lf 3473755) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 131403384938639) (lf 6715425574329711493144) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912455598217) (lf 8707610890496253411364) (lf 114912455598217) (lf 114912455598217)) (lf 7852630117)) (node (node (lf 84023517438318590189256710) (lf 13690830915) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 134702859460757) (lf 1008905279020367912) (lf 134702859460757) (lf 134702859460757)) (node (lf 53331750412365) (lf 7674674293757002055728) (lf 53331750412365) (lf 53331750412365)) (lf 61029808201775)) (node (node (lf 14765490316) (lf 112155421147203) (lf 14765490316) (lf 14765490316)) (node (lf 105565532897432) (lf 6789077433839769534472) (lf 105565532897432) (lf 105565532897432)) (node (lf 135804250415303) (lf 8707836088069808390212) (lf 135804250415303) (lf 135804250415303)) (lf 140753999085758))) (node (node (node (lf 2617319431) (lf 3375425) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416781) (lf 12214452278) (lf 59926672416781) (lf 59926672416781)) (node (lf 125908377215173) (lf 1044942875219492878) (lf 125908377215173) (lf 125908377215173)) (lf 6376054863)) (node (node (lf 9961593097067773902854) (lf 3457393) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 4362477613) (lf 963853888912998424) (lf 4362477613) (lf 4362477613)) (node (lf 7181279307) (lf 8781478931584518651940) (lf 7181279307) (lf 7181279307)) (lf 1892455)) (node (node (lf 118208171532423) (lf 878288798956634136) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107957927) (lf 900814491796176940) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839167571) (lf 8707836077074692112432) (lf 5839167571) (lf 5839167571)) (lf 16577896691)) (node (node (lf 158336117096472) (lf 100065759117336) (lf 158336117096472) (lf 158336117096472)) (node (lf 1564843) (lf 8707610875103090622472) (lf 1564843) (lf 1564843)) (node (lf 53332287348821) (lf 1099005865715728454) (lf 53332287348821) (lf 53332287348821)) (lf 3449251))) (node (node (node (lf 13356032135) (lf 3293511) (lf 13356032135) (lf 13356032135)) (node (lf 130304812916909) (lf 123158724870216) (lf 130304812916909) (lf 130304812916909)) (node (lf 118210990497927) (lf 8707754996888236507156) (lf 118210990497927) (lf 118210990497927)) (lf 123709890961617)) (node (node (lf 14161191059) (lf 3441021) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 774706005648179230) (lf 12148170899) (lf 12148170899)) (node (lf 114912724082885) (lf 140753058955300) (lf 114912724082885) (lf 114912724082885)) (lf 128108541542600)) (node (node (lf 31337759301641) (lf 878307491057238046) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651925158) (lf 918833288352202804) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311307530437) (lf 7969885253729721565240) (lf 119311307530437) (lf 119311307530437)) (lf 1103514964915290292)) (node (node (lf 88255274414891845003001860) (lf 112160789856286) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564735) (lf 8781478916191355863048) (lf 1564735) (lf 1564735)) (node (lf 103971162662587912732344344) (lf 1071984269159415896) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3178773))))) (node (node (node (node (node (lf 286725) (lf 3211543) (lf 286725) (lf 286725)) (node (lf 1026915284114751620) (lf 10604216350) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4228309023) (lf 8707745983091911983112) (lf 4228309023) (lf 4228309023)) (node (lf 123709622509721) (lf 1153051261475323992) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 40134926082057) (lf 3375437) (lf 40134926082057) (lf 40134926082057)) (node (lf 8707709976289488486564) (lf 123158993305676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1035937878814244998) (lf 9076861015148939018260) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1013431976714764496)) (node (node (lf 1220629) (lf 116561319460899) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 810734799580200990) (lf 1482805) (lf 1482805)) (node (lf 130305886871693) (lf 7305703377987562766374) (lf 130305886871693) (lf 130305886871693)) (lf 15638233288)) (node (node (lf 31337759285257) (lf 864785697394393132) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515577) (lf 8265105215404137693238) (lf 1515577) (lf 1515577)) (node (lf 119311307415701) (lf 7969930289725995352120) (lf 119311307415701) (lf 119311307415701)) (lf 13798700558169410289718))) (node (node (node (lf 1597587) (lf 3375405) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 112161729380396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115557171377) (lf 9003074032256896827400) (lf 106115557171377) (lf 106115557171377)) (lf 778315)) (node (node (lf 1006739467) (lf 3359063) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221931) (lf 711652312329994264) (lf 131403519221931) (lf 131403519221931)) (node (lf 119310502125765) (lf 1044943975268007958) (lf 119310502125765) (lf 119310502125765)) (lf 1925351)) (node (node (lf 12147925125) (lf 13087703092) (lf 12147925125) (lf 12147925125)) (node (lf 101716973740181) (lf 8265105202209998159902) (lf 101716973740181) (lf 101716973740181)) (node (lf 61028331806735) (lf 1044949473899970598) (lf 61028331806735) (lf 61028331806735)) (lf 68726792233005)) (node (node (lf 828746454143238280) (lf 954868679756505152) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362543129) (lf 1044912088490803208) (lf 4362543129) (lf 4362543129)) (node (lf 65426780905495) (lf 1153055657374416952) (lf 65426780905495) (lf 65426780905495)) (lf 1024123))) (node (node (node (lf 13221568645) (lf 3408183) (lf 13221568645) (lf 13221568645)) (node (lf 11745468587) (lf 105565196386356) (lf 11745468587) (lf 11745468587)) (node (lf 1613893) (lf 6125057700878335901710) (lf 1613893) (lf 1613893)) (lf 8389369933)) (node (node (lf 11610988677) (lf 3440993) (lf 11610988677) (lf 11610988677)) (node (lf 8781505959783715618958) (lf 7822230218754297856024) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311039013001) (lf 7969786163542802956324) (lf 119311039013001) (lf 119311039013001)) (lf 15906709733)) (node (node (lf 118207768879251) (lf 14227767363) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002839869819446395028) (lf 1008911876090232872) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510223437) (lf 9002839867066505691184) (lf 6510223437) (lf 6510223437)) (lf 7449976881)) (node (node (lf 105014031999119) (lf 112163273277516) (lf 105014031999119) (lf 105014031999119)) (node (lf 499739) (lf 6789140484234552836104) (lf 499739) (lf 499739)) (node (lf 135804116164759) (lf 9003074065242245660740) (lf 135804116164759) (lf 135804116164759)) (lf 17248813248))) (node (node (node (lf 4764917767) (lf 3547567) (lf 4764917767) (lf 4764917767)) (node (lf 90673421238057828838834188) (lf 109964048269376) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7822338331541218279556) (lf 1062977064938602510) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15101321375)) (node (node (lf 783713206178758790) (lf 3408249) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105564995961004) (lf 954846692208443416) (lf 105564995961004) (lf 105564995961004)) (node (lf 1053954476615417994) (lf 7969930278730879074340) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 6912794663)) (node (node (lf 7896026205551489900690) (lf 878307490654584856) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135802505339063) (lf 7084360467899201519662) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430134419) (lf 140753059053616) (lf 14430134419) (lf 14430134419)) (lf 16309182643)) (node (node (lf 417827) (lf 116558433779736) (lf 417827) (lf 417827)) (node (lf 4362575917) (lf 7674638242969750470664) (lf 4362575917) (lf 4362575917)) (node (lf 53332287348761) (lf 9002983999846767853648) (lf 53332287348761) (lf 53332287348761)) (lf 3211529)))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 1106053) (lf 1106053)) (node (lf 25841275035655) (lf 12885426216) (lf 25841275035655) (lf 25841275035655)) (node (lf 12953575583) (lf 9002902895471056437256) (lf 12953575583) (lf 12953575583)) (node (lf 119311307448473) (lf 140753327947884) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 79791760605869319544422404) (lf 3359055) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8707709976289488437388) (lf 15033172046) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535120453701) (lf 1044925283570057238) (lf 44535120453701) (lf 44535120453701)) (lf 1153045214430691536)) (node (node (lf 10182981059645284720658) (lf 10940039198) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 64324987412517) (lf 810734802667208734) (lf 64324987412517) (lf 64324987412517)) (node (lf 130306155323533) (lf 8707655927592038826022) (lf 130306155323533) (lf 130306155323533)) (lf 15906726091)) (node (node (lf 5973155865) (lf 954857684640227372) (lf 5973155865) (lf 5973155865)) (node (lf 35737953558553) (lf 7896161332227578953792) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704470204565) (lf 1044953873154506808) (lf 134704470204565) (lf 134704470204565)) (lf 16577781943))) (node (node (node (lf 1409359877) (lf 3359023) (lf 1409359877) (lf 1409359877)) (node (lf 31339370061863) (lf 123156845821996) (lf 31339370061863) (lf 31339370061863)) (node (lf 1153027620231151800) (lf 6789140486433576091660) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1810643)) (node (node (lf 11476787339) (lf 3490135) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155279) (lf 963853888912687128) (lf 105015240155279) (lf 105015240155279)) (node (lf 128107132035271) (lf 9076861016248450646038) (lf 128107132035271) (lf 128107132035271)) (lf 1990891)) (node (node (lf 1237015) (lf 12885450816) (lf 1237015) (lf 1237015)) (node (lf 103916265447589) (lf 900814488306286632) (lf 103916265447589) (lf 103916265447589)) (node (lf 100949364644900102929465414) (lf 1062977066549215270) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 130307833233580)) (node (node (lf 972878684850651272) (lf 918844280247222339) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101717107974297) (lf 6789041405042750504968) (lf 101717107974297) (lf 101717107974297)) (node (lf 103367511405016791359471638) (lf 8707755023276515573828) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 14020088513050138345532))) (node (node (node (lf 11074183301) (lf 3522871) (lf 11074183301) (lf 11074183301)) (node (lf 15772016811) (lf 116560312827956) (lf 15772016811) (lf 15772016811)) (node (lf 97926090784102505085681668) (lf 6494001589552452780046) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 14832804045)) (node (node (lf 918828891447050372) (lf 3195235) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737416622125) (lf 8264961083723387158552) (lf 35737416622125) (lf 35737416622125)) (node (lf 7969930299079227113608) (lf 9002803831672416895012) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16443613413)) (node (node (lf 100615582834823) (lf 15033172003) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772698647) (lf 6641611587432091074604) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159329734856) (lf 1044943977012838448) (lf 123159329734856) (lf 123159329734856)) (lf 202317522370608)) (node (node (lf 122058542669966) (lf 117656066375747) (lf 122058542669966) (lf 122058542669966)) (node (lf 417835) (lf 8707601867903835865096) (lf 417835) (lf 417835)) (node (lf 9076798002144061571270) (lf 8707800060372300988486) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3227907))) (node (node (node (lf 11208302727) (lf 3260741) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577771) (lf 117660629778496) (lf 130304007577771) (lf 130304007577771)) (node (lf 1630279) (lf 7674584206371291693076) (lf 1630279) (lf 1630279)) (lf 1843297)) (node (node (lf 95668115988614) (lf 3506553) (lf 95668115988614) (lf 95668115988614)) (node (lf 12886352044) (lf 900806791724859422) (lf 12886352044) (lf 12886352044)) (node (lf 44535388872717) (lf 9002947946860493013028) (lf 44535388872717) (lf 44535388872717)) (lf 15638257831)) (node (node (lf 1253401) (lf 954846689523949592) (lf 1253401) (lf 1253401)) (node (lf 100617327796375) (lf 7084369478396991160372) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327403610181) (lf 7305793459875714990136) (lf 64327403610181) (lf 64327403610181)) (lf 8389566517)) (node (node (lf 1466531) (lf 10603528222) (lf 1466531) (lf 1466531)) (node (lf 8389107757) (lf 8781442887394336833544) (lf 8389107757) (lf 8389107757)) (node (lf 6510288981) (lf 1108013065641574480) (lf 6510288981) (lf 6510288981)) (lf 3326217)))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 1597573) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 14362001448) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564855) (lf 1044953869933281288) (lf 1564855) (lf 1564855)) (node (lf 977398781112287384) (lf 1153055660864077932) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 110511187370117) (lf 3178833) (lf 110511187370117) (lf 110511187370117)) (node (lf 61026184060943) (lf 14228095060) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535120453641) (lf 9076590800270807924758) (lf 44535120453641) (lf 44535120453641)) (lf 843843)) (node (node (lf 117108257235091) (lf 1597480) (lf 117108257235091) (lf 117108257235091)) (node (lf 64324987297813) (lf 7896071241543333707806) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854109071898132676) (lf 7674674288259443916838) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1071986469458493610)) (node (node (lf 119307280507029) (lf 864790095440904244) (lf 119307280507029) (lf 119307280507029)) (node (lf 3825655833) (lf 1008918475039309900) (lf 3825655833) (lf 3825655833)) (node (lf 9002984002601856041108) (lf 1062977067757174840) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 7986913337))) (node (node (node (lf 2483134469) (lf 3211569) (lf 2483134469) (lf 2483134469)) (node (lf 26940786647049) (lf 105564793733166) (lf 26940786647049) (lf 26940786647049)) (node (lf 565315) (lf 1044931879968833548) (lf 565315) (lf 565315)) (lf 1728715)) (node (node (lf 1155085) (lf 3359067) (lf 1155085) (lf 1155085)) (node (lf 131403384971431) (lf 7527046284777389129752) (lf 131403384971431) (lf 131403384971431)) (node (lf 128106595147913) (lf 7674593222366639472676) (lf 128106595147913) (lf 128106595147913)) (lf 1990819)) (node (node (lf 47830836371475) (lf 13422362691) (lf 47830836371475) (lf 47830836371475)) (node (lf 134702591025317) (lf 95665833492520) (lf 134702591025317) (lf 134702591025317)) (node (lf 100949364644899552838074382) (lf 1153055656166457382) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1957999)) (node (node (lf 12617678988) (lf 954873085252239432) (lf 12617678988) (lf 12617678988)) (node (lf 105565532897460) (lf 7969660047360073564168) (lf 105565532897460) (lf 105565532897460)) (node (lf 119311441748119) (lf 8707800059272789360708) (lf 119311441748119) (lf 119311441748119)) (lf 17248936127))) (node (node (node (lf 1105927) (lf 3473723) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 105565330604086) (lf 24741897609229) (lf 24741897609229)) (node (lf 117111747322053) (lf 9002803819577788989454) (lf 117111747322053) (lf 117111747322053)) (lf 6510338135)) (node (node (lf 43433863536651) (lf 3375473) (lf 43433863536651) (lf 43433863536651)) (node (lf 4362477615) (lf 864774699660869656) (lf 4362477615) (lf 4362477615)) (node (lf 8560262142083443753096) (lf 7969822192339821985828) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16443547813)) (node (node (lf 118208171532435) (lf 1015875) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407855638) (lf 810742499248603180) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15034097864) (lf 1044949474571059248) (lf 15034097864) (lf 15034097864)) (lf 1990771)) (node (node (lf 6510092319) (lf 94568200896536) (lf 6510092319) (lf 6510092319)) (node (lf 1548467) (lf 7674593206973476683784) (lf 1548467) (lf 1548467)) (node (lf 9076798002144061472918) (lf 9002983994349209714758) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326211))) (node (node (node (lf 13355835527) (lf 3211591) (lf 13355835527) (lf 13355835527)) (node (lf 97318390243469) (lf 13422411848) (lf 97318390243469) (lf 97318390243469)) (node (lf 98531217785703672605851654) (lf 8707691946493453205524) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 123710025179345)) (node (node (lf 5570224147) (lf 3375485) (lf 5570224147) (lf 5570224147)) (node (lf 7717953587) (lf 7527046288075924013086) (lf 7717953587) (lf 7717953587)) (node (lf 100344237589254090412032012) (lf 9002983975657512042532) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16577781959)) (node (node (lf 48929945346069) (lf 774706001822973982) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802505322663) (lf 864790089736650804) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400632900) (lf 8707746009480191049784) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 134706416615604)) (node (node (lf 55528894308389) (lf 100066161770526) (lf 55528894308389) (lf 55528894308389)) (node (lf 12685058221) (lf 7969822176946659196936) (lf 12685058221) (lf 12685058221)) (node (lf 6510288969) (lf 1153051260938453072) (lf 6510288969) (lf 6510288969)) (lf 3326221)))) (node (node (node (node (lf 1597575) (lf 3260711) (lf 1597575) (lf 1597575)) (node (lf 819750800901554310) (lf 98967589650476) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1581121) (lf 1071984263790706696) (lf 1581121) (lf 1581121)) (lf 761939)) (node (node (lf 900803497552822404) (lf 3391829) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 91277957943850287122169870) (lf 711652306692849688) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48933166948361) (lf 9002839852772854530070) (lf 48933166948361) (lf 48933166948361)) (lf 1925349)) (node (node (lf 12147957909) (lf 11678277678) (lf 12147957909) (lf 12147957909)) (node (lf 93091568007182266614972436) (lf 954849988058923038) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8707854107422429315212) (lf 8781478932684030279718) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7315693645)) (node (node (lf 101715094446217) (lf 1008905279020490804) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339638497305) (lf 1098975073886666779) (lf 31339638497305) (lf 31339638497305)) (node (lf 65426915254343) (lf 140753059119160) (lf 65426915254343) (lf 65426915254343)) (lf 206716105818168))) (node (node (node (lf 4630814725) (lf 3424565) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 117659421818926) (lf 1400875) (lf 1400875)) (node (lf 1614019) (lf 8707691942095406694412) (lf 1614019) (lf 1614019)) (lf 6510321741)) (node (node (lf 9887797121270128132100) (lf 3490139) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7010555477762724118670) (lf 7084360455804573614104) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107668906181) (lf 6789194542823244169252) (lf 128107668906181) (lf 128107668906181)) (lf 7315693637)) (node (node (lf 84023517546404981246148614) (lf 13691805772) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702322458773) (lf 98964368425000) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436465229) (lf 7969822198936891752496) (lf 5436465229) (lf 5436465229)) (lf 16040943791)) (node (node (lf 120958896734348) (lf 112163272900684) (lf 120958896734348) (lf 120958896734348)) (node (lf 105565532881048) (lf 7969669054559328321544) (lf 105565532881048) (lf 105565532881048)) (node (lf 119311441649815) (lf 9002983993249698086980) (lf 119311441649815) (lf 119311441649815)) (lf 140753998954686))) (node (node (node (lf 4764803079) (lf 3408193) (lf 4764803079) (lf 4764803079)) (node (lf 59926403915789) (lf 116560447045686) (lf 59926403915789) (lf 59926403915789)) (node (lf 117111478853765) (lf 1044943974731137038) (lf 117111478853765) (lf 117111478853765)) (lf 6376054815)) (node (node (lf 9961593105863866925062) (lf 3482023) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 4362477609) (lf 1008889885857792024) (lf 4362477609) (lf 4362477609)) (node (lf 5167996939) (lf 7674728330355460833316) (lf 5167996939) (lf 5167996939)) (lf 7449927751)) (node (node (lf 118209782210711) (lf 774702703288090648) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107957911) (lf 8265060173910305767468) (lf 101717107957911) (lf 101717107957911)) (node (lf 7718215763) (lf 9076770958549554233392) (lf 7718215763) (lf 7718215763)) (lf 16443662547)) (node (node (lf 1297089473536049176) (lf 105563317338136) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1466539) (lf 8781397851398063046664) (lf 1466539) (lf 1466539)) (node (lf 5973401685) (lf 140753059233862) (lf 5973401685) (lf 5973401685)) (lf 3482023))) (node (node (node (lf 7305658333200028598407) (lf 3342663) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304007577741) (lf 13422788680) (lf 130304007577741) (lf 130304007577741)) (node (lf 127007083520135) (lf 1044949472692011028) (lf 127007083520135) (lf 127007083520135)) (lf 141302345474265)) (node (node (lf 12013723795) (lf 3473789) (lf 12013723795) (lf 12013723795)) (node (lf 16308936883) (lf 7527055295275178770462) (lf 16308936883) (lf 16308936883)) (node (lf 130306155323595) (lf 9003074047650059616292) (lf 130306155323595) (lf 130306155323595)) (lf 15638249700)) (node (node (lf 48929945346057) (lf 954849988058832926) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651925142) (lf 8265096207105371308084) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311307530389) (lf 1044943977549709368) (lf 119311307530389) (lf 119311307530389)) (lf 134705476960436)) (node (node (lf 88255274414894044026257412) (lf 10603839518) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592311) (lf 9002839845076273135624) (lf 4362592311) (lf 4362592311)) (node (lf 123709622509781) (lf 1099005866923688024) (lf 123709622509781) (lf 123709622509781)) (lf 3195157))))))
set_option maxRecDepth 524288 in
private def p28880 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d9e05480e69ecb02a40674f638cda073a7b0c75d0ef5398e73186389dd310347744f5f81d60924054828c9ebb10fc324864b08d93a4e20884308d1f3a4c0e6468d8d1e18b4346485987a6219c42c484991d621227adc65103753d6633386869eaf02a40744f5583da09240144f539e520242795c05f1e553d4605684e69e9f0d4410b4f4d852628da7a5c40d08593d2614887429e8f1b9c7a2c43908ed3d0e2a38a129e830bec1f04f3f8f2e1e546c74f3d83d61bd435c4f3b80ba017c6924f39842e3cde07787e49e6b04042db85689e671bd403782229e633cc452a876d149d3cc63b78771152d20464088f2f91ea1f9a41cc8e110713cb62be86389e4f3c74793808c912f3c1444b4f2b887211dc0468f2990ea3c9e47987e49e4b006c01080e89e47091c15f4f218aee3c7e47e88a191d62282718c7a71c613c7621c81e5103221d410b878508f13c6e3678f198e5a38943974f17897e1bf278ac6e90dfd3c4e0f18e7703fd3c4630587c69e1f196433a4f0d8802108a785c8fd11d31e843eec7dd11d123e61f487aa8fb723e43ed88e70f493c2632087a89e0f10dc2284473887211ca782c8f310e907ee0f181fa8f571e9c3d54f0393aa0e9c5074f01838627ba3d4c7a70f513bfe4f489dd0272274a77ec7a707da1eaa77dc6e90df93be61d987c69def1d0c12383e09deb09bc1f04ef38ebe18e2778c4db0c7e13da777c66d083a1f0271ec4151c793bb633487910f7d3bae1f787270f5d10d633284349dd3091c17182c49dcf191c3908e30886b1f1420887c0886707a402286d7066e0822051c43507aa10ca050c0a3001e0282772c06d01413b8e02884668f9b00343e687ca9dc31c442734edf815a1404067448b80f6122a735c2e31cd5122e22085cd0dee122a768c5cd1da13b7620d87c29db71b2c2324ed98d9a1c0276bc8b50fd53b560f583690449200e40a810b0fab1f54401458b895e1c122c0c5810b1618e2769c1eb0dde088a768c3791d613b3e36486fe9d9b1d74765c36d0f253b2618183e09d8f193c28e4ec5888212bc37684889d870bec1be4ec180a204b26f7cd891bc61e646f74ebf81f205a275ec5610c713aee2548eac9d7323d43ff4eb78db2014c2344eb5918221c2759c8f510213ac63ae87929d5f12bc756c6ed1d4d205e07d83e08fb31f6440b4eab85520a8c1f048b591aa22d2754c0b101d1121622084849d4f11042434ea58de61bec1604ea188823a82751c2270dea1be43e14ea18df6121a74fc6f904493a7607f81629d3715343434e998c9a388a74bc3fb1c413a56094811b005138863288e209d2703fc1f04e918882122a747c4410df6122a746c1eb0df6089a745c3f508613a26325854d0a311fd647087f4911f24144474e8790de200646a88009d0b1d743ba48438c9614623f0c7e110853a0e47a886a914f1bec1124893920a229a3efc7df112520a647d88289d0338b44624e7f914e241447b48af919a22ba455c7dd115539f645788cd109939ee3298e7987ea06f273bc8711182205273ac3f3147138963298e249ce71dbc1f687ac9ce307cc6644e6f907e23ac47e4707848e0b02382c7050d3a1c1a736c8f90e461f6c46c875491bb1f7c46e4e6b87e610b2734c3b31c51399e1ef82c89ccb03240de4e6183da07bc1f04a39848e0a2a3a8c4e30c710ff61fe854d0d0619ec32587c514721d423f1c7e3108a0d5a72ec3ff1c7d390e41784229473299c7218a38956b1e0439b87c2947328e47128b5d0a722ad25aec3e907ce2d7255acab51449396e07281ce956b0e9c16e8e5b156a29fa72dce5b08452ad639188630fbe23743aa4a39956a278473081b90a02032431c8a391cba398e08081cc9cc3044c08e8e5c907b23ec41e4e5d947207340e7814901c6397272fc443088a18e272ec939126a00a272dc3ff14b139662ef855d0af5395e2ae85ac9cab38bc3aa4ab587c60f9c55a4e5387d2100c16e8e518e46235a727c72304c9393617d8e4b848e0fdc1f04e438a72299c7218a39039a073c71e807302be055406880e31c4a24e449a8a7714fe28944f08a7b00520b7431083a70bda032439b81bd03721f0c1fc81290f160db452487790ede364a51cce251472391616e8a24947329fc4fd8a2503a6100c39189e11c96235e3d3839d0ede108c3d5882f9c5a217a3a8c82f14cd18863d383ef0e461d4446b88d90fc61f6c44788f90f5e1874310482f947220bc06881cf1c8920be51c8e43105d2b061d3839d158120be200882f074e0e744f08e4b949239261fc8e47823e06ea722ca7701b227ea721c3e914fd20be16b842310ba1f8c4178a770e72389414f8241144939060de81b907f204b271fc2f306ad38f60a581cc9c771b2437e4e398daa11aa077c8f3103103b6076801901dd0ff62a6864b0f8a0ff2432c7e110c920d63f0883487fb299c1fe841d13f50ff61fe83d503a6278471281bb1c42047c512810714f229241f382dd073a1dc4211885f0fb620f419181f314212d4e0a781ac956b389455a83ed16b920ce46f8832956b38940dd8ab5023e2d4a71bc905105d38d607c80289c6715842ca4e318ea21ebc717c8d91c5b23ec47c4e2b80d603a2310c6210a6938a61f8842c9c4f0fdc1434e25819a388e1fd81bc9c4304840dd4e1f8d5e1a9c0e6814d02961e4a70ec2d70e721d4a70dc4e10a2d) (ReplayFast.packedGroup 6 0xd341b58cf11f6e169c43a887b11e623543f288090e3a339c0bf87578116001409f471d80be3fd40bc808a88ef338c02f8439046608ec65b8cc503d61bbc1118fe10e3a0aac1488ced18961b7c23b887510f223cc47087e50ff6037c001818b01150eae67483ab0eae3d3e37686e58d8e1bfa049c6e51e9d024620d83e0800302440008092a00b0dac1124ff18e1a1d0a75fc1951d7d1d5e674875707553fbe21f8fee8eaf338c3638ff1196e1d5c7fa8fc91e3b1bac37f47578dce079402f9009042a0a4421c808d1e561f9c3f787e511ea216c47988cf10fe3c7467886eb1fda1abc3ab869b0e764012804c05f0872208c40c885b11e621fc3f28479012202342f68ff99fea339a7f8c6c72001241e3c9837919190eae6748ceb075620ec6738907196e01747f88cd520121f9c47a886b1ff23ab42548cdf086e00cc22984510bae15c47a9856b09e633bc6378cf118620ce41aa8049191a06547b54f53886e3d4a804c6ed08820244046817f031200ac0198fbd191a31bc66f84a90d9611ac23484890ac2163428285cb0c713fe602e81e50fce1fb447a88c110d6208410b86970dca33c475684a919be3d4e01984530bae15c47a98cef067231ba7f8c83b19ce01740c880910fce23d443587ed1182208402e879919e633c47f8834d069e3fe42e68c8c9fe3079410b86e11fe1241e41d8ce70dda07ac4838cd5044a0dac67886ed200f1e548044ff98dda1104244879309521d7466f8f6119dd3fa625484869e5f3cbc4354f618066175a7a9c03308a6175c2b58cef0d923d82483c83b19ce1e6c8038cee90a307943728355042d20ee37684410966121a3b5c7570eb233bc364877a875733ac6748ce30872017c7a98ff5011a1fbc3f6885b118221fc4108fe9069a3ff465b83ab19aa0dac1b48cf11f6e32321d5cce900be3fd404687ef10b621fc21c8ff9191a3edc67883ab0dbe3f921d5c05f19d23fd40468ff9191a05f43f688c110423fa41a68ffd196e20ec42887e711ea21ac46783ab1e5503c630a86190ad612fc07843ab99d21bbc0f5834d0872088c148871d198a3b3c1d5471d9fc20aac676852d18950eae677842107560b8438e8771062a1dac2298c6f0d36337c7ff89070d963fbe0288fee9ff3017c7fa808d0fda23044108fe9069a3ff465b86ef1ff233c43cb90099d9e33ba803c6c9200140163a18ceca0031bbc37f4ffd83ca1b9c10b4fe980be3fd404687ef10b621fc21c9001191a3edc6788ffd1fd140063f388f5119e1f944799000a0071bbc76a4fe99fd232da800d00119e21b8c78e8ffd196d400621c86eb1ff2170465b879303ca1b9c3ab869b0e163f927ffc56b0b0e03c62298cde814b04ec00681c1014a03540788c4a9ffb1bbc7fdc1eb04493fe637781eb06f208927fac02b006600bc7fa4ff7883a19b43df4ff598de337c2c3843f0d963fbe25f846a9e7307940be834f1e7202427a9cce300be33ac6738fef19aa3d4c65b81eb0dde3b541128c8d06d605fc67880911e523f8a7a9cce719c6017c21c86e71f923fd47a94fe98dd63fa27facfef19aa0db4375805f031a3fa40484ff3852608527f7c05f087206443cc879b012233cc6788cef0fde1fb4375875d10b6230443f88211fda32dc7f78379191a168423c86df1fe31ecc6764fef88721e4c3d9859d19da1b7c23c4fed88720794373821708f20d347f5c59d0f253d4e64685a102fe3d4c23c4fe98dce079421c87e70fde1fb447a885b1182233c43f882108f208542ce82911fd13f266718ce700be33c47f1887511e61f947e44fe98f261abc3ab87430d361c2c6764fe78a5a3f9667687b319e53f8e21c86e30b3e11e27f0c2ad1da53f7e0d280a09fbb107433681cc9fb709ec13683e09fb33a0c43b4fd7853233b27eac85b10fd3f4e007801b0b120ce40964fd1885633ca7e7c8c110413f360b781a5033e339c63785a101e63eea7d3c6350a2d00262968cec800f01e465b807b19c61b9c0398c4b00060004003800905263e9c10a81c11046216c43f84790b3a167c0b38fcb86da33c27e4c18d01213f1e14a82149f8b1cbc35787748baf10dc360856f08a517562ea86330bad3a8603e8ea09f87180c7e0c5610ba53efe3ae86d50d713ee67db8fb9027d38e621f8e389f7b00c40168c309f7710e423c813d1f733e5c43d4fb78dc6169c23c4fb591821fb27d9c19b070701b404f438187020f6c1c14fb180823d927d7c061038604f27d6c5610b2d3eae3ba82ff0ef13ea62088e689f4f0794149821501b63e9640e8fa391c21fea7d0c5bf09113e7e009800f02c53e7600781649f37079411982151f333cdc04744838882120a7cbc8d510110d2e03b8486868f0d2c1eb83469f2b19247c9c6630d0d229e03e88a69f2304847c7c6510b2916f62de84829f1b15343bf4f8b89763e2636586fc82d705ac5bd83ef16a105ae1f483e507ce2d5a0b3c16b0036059a7c3c1e90096080a7c2c3a9074a2afa3bfc6490c161a1a3bcc77f0d421de239ac02101863902399c7350d3e1cca7c1c689098e1a2a7c0c54d0c9614827bfc2651efb23fc415c8df10552e463b7877117213dee0dc80f91c8120b64818e4f10ce20b27bcc5830c713dde3ae86d50eed3dd61ea8f738cce073a7b8cf5d1edd089e20a8419044d3dbe33286869edb104c1bd4f6b81f204b27b4c0a901d5)) (q (ReplayFast.packedGroup 6 0x15c44f3823d13d23eb42b086c90b2618b478e85ce847b16742cf8fcb02d103d667380831792338c21c8c8d00ce168407a86e708f221dc47a87ff047a02640158043063e31ba11ec5a10872019c23c887711ea1ffc0cf8c6f01e600f411e40f599c6339c64685a100ce33a40418bc9087232dc07a81eb0dde08940cf834d06d631bc67880f31f7121063648f14904b00e418fc0f3047b15c408640f599c6339c64685a100ce33a40418387087232dc0f586ef044a0d341b58cf10baa3edc557887b047a1e5446a882519de202446f813f108203d4079831f18de0ce45644ff98cd63fa620781ce9fab1b9c0f2834d06da086467888231faa3f8a3fdc063087216840e184791f7621e400580db91c21fec06d446b887e11aa7e8c51508f13f3e06f8fa310f13d3e7a78cd49f9319440dc4f4f9e9e1c127decced0dfe3e8634f87429ea70f7c15f4137826e1e4a7a8c29105d13d3e2658ce70f321e6c6788cef1e931bac7674f2787b20afa788c6ef09863e2277ac8f31009144e21f804d0a251e0e2c385890f06337a76ac331064e0f82483cfe30a2a024e0f2809286cf0d841b38fda91c71bfc38286cb099d21f6079813e8f0f12cc382470b8dda11042598fa08d7f0aac769469386be0f822e1c29101d514567e7887c8a27145423443ab8a26141431c42e78b8618e2092c57519dd020e67480830d760b9c4838cf1075620ec65b8231198a08cc66a805d0d761a440408ce30d261b9435486ab0e0a04941188cc50466335438286bb097e337c3608cef19e610ac385469399e20174349869119d61af435f8cef19be3fac6738fe30b3e21f443a88c111e6238c3f2878719e201741a683551ea23234045802f18de0ce40ca83ba920f1aec78e483b8d7640021a8c05d06a2085c40c88f30fca000404681911ff11e0e3608cee8d2b017c7f143ab87563d3c34a437186e20ddc1f046958d22338c02f86950d761bfa1d5cceb0d7e337c21f83ab0dda3fa21d5c69119c6017c1d586958dde1bac65b8cf11f923fd479343ab80be33ac35f8cdf0d7a33bc35d8f1719ce11dc3f7885b10fe3f8c678875d075511de0c6800087571a5434887ef0fda216c460887f104211e47f6859d0b42241c65b408399d2020c1d5445182fe016c23b427d82fe1b8c3ab408381061b1c13e82e78dda1bfa13ec083014a33c4363808119c6017c37186e50d561a9c37786e9196e08cc1188cd5198a1c1413e812599ce133c7f1887d10ea230447988210fca0b9c7e883b7077a05bc045802b005e3ef46378515024a11b2173cce703ca0d3410c82911fa20b9c13f8fbd107509f61188cc504663354678827d08a20d54646819d1fc111467a8878284fb1c1425f8cdf1fea079467886e300be10e4363834d0f063b5414884130432206c41188f510b621ac43f84511f6e13a4646873106be09f477a4ed59daa33ca467c8f5119e1a6a76ac16f08560b9c1df827d04de0bec1f083651da91e0e7fa81e519da33c4371805f0f06022c3f787ed10b6230443f88211e8e1cec10c470b9e221dd2052c6c71e39020e04186ed014a339c385900719e11c2e3b58cdf0066339c3858cb700ba08cc66a8f5310d623d43f3883b831a022a385c6ed03d61c2c112476b8dda1c762548f888e17339c1b5837919aa32340c8805b20021b2c3648cdf19de11de01985d71e5e022a052c83b0107338c02f8ceb08ee335438e8cb70462331405286a90d3a1ba43758ced0e163d240b780831ea21dac804c18d19cd3d460b78fe08ed733ac3748ced0e161bac67886e703ca10e41a68f5110ee21f447a88c1119e21ac410869b04320a447f58cdf08a615ac3b583ad05d93d4637486eb0d4e1aac35486e7087211e42ce8feb19be33b47a38cf11f6e32341a68cf30e0a1b9c0f28439186221c446088210e720862618c0f108a2182c33c867f09d213cc79a86391ea230c27f5c4bf0e093d2667886e703ca017c21c878319ce3f8c43b887511ea23cc46787e50d36022c3ac8033005e33bc66f8c6f0b1e0ce43bd478399e21b9c0f2805f08723fd404587e70fde23d442d88cf10fe1e0a052c71d196e08c466280a519ce063402f90090e3a32dc373900b00be3d2421c87ef10b621fc09b8feb08f1402e0c6834d00be1d5c646836d201333c47f1887511e61f947a4c08b0066337c36586fe8eaf017c21c85a108f221d443d88f311aa1f944048756814b33ac052816f1e923f867e883bc9e9333ac052816f1fea1c7465b86e703ca017c21c834d1fc233c437f86a30d4a1a7c36586c919be33bc3ac900910e2230446888210d3608643858f48a01333c46778759069a32dc37381e5087233ac228845309e615d46188c6f20161a6c46788f51036402410c8f499e9233b2805cceb0e1633b467980490f6e10ac1df82fb06620e141f080f9015600a23c1c69b0f0611e2804c6e703ca206c10c829105323da46254fe186da3b560bc8c8c814b3fd438e8cb70dce017c21c808b0fce1fbc3f687e50fd223d442d88c111e62384467886b0f9621fc4108805101a3d1c23c859d014a04dc3c98cf11f6e32340ce83bd02ce03c420f81c10cde077a09bc6a10dfd02960f2834d04320a440528c8d06da33c437f869f0d921d0c6778ced0eb21c2c34d40a58b3a0294079813718de068c078866f03b91c7602f843903d61bbc76a8225191a) (ReplayFast.packedGroup 6 0x1d6607e86388b1b16347bc4453886e114a10bc1e5042d1d5e2d084788e1707947e34709809200a234cc0ad0c71173603b8e908b931be4802457f8e1e18e2243cf3701110b9e2e482e688a301ec38543778afe18e21a8c44100f61734244431f888201c4243413791e61fe206ac6cb01a90496332868a800f33a400380f1891a1c1206ac5871fdd024e482885307a5020e3658f16800f33a4041800700e22f2403d8c8d0dda1e1c67384510dfd00260f2829300023cdc10940078106015c6748ce308720024003806d00de01ac6468cb718961b9c04980d50016339c2d0847910f6235440481c302f605041a68fe081ab01bc65b806b1896331414986e700da32340058ce702f61fea049c1c31f99001e6748083179203c48048ce9010600245e48093196e338c373812501aa001c66280f100e6015c00e800f003600640c08c6f1fa633bc7f08bc91fea1b9c0f28439069a0d941b6835f19e21d6409b83ad084e04b41f085850f060c7c0de88711fb6230446888210d360864384829104a504de62586e703ca0efc19883e1026e0864411885b10fe04f467686e9054e1c4c3a1413785220bb2003c0731896015c118817f103223cc3f2808d1fea001c67340f181aa01cc625812519c6024c65b86e71792002402b801f01e2339c1a88cc5026e21d447987e519ce2f24671808b0066337c3658cf308560ef478a8fd71fa904de6738ce31fc604da1a8c0731896015c11880071f3205fa078cce31fea022c7fa86e708721f9c3f787ed11ea216c460886b10fe208409e847919da1674374817f198a1bfc38286bb0d421a7c36586c701e21d0c66f8ceb0cca0ac46188ecb0f7d05fe0f282311fe503565e48c8d02f2024c6468cb701aa338c3738ce702fe2f2213ec3f9077d03565e48ff5012601fc646812519c632dc37381e50872015c04587e70fde1fb43f488f510b62304470886b0ffe21fc410880d1f6e11e4678859d01aa31bc18f86150cde07740e0813901da0a4410c412582de338c5e4800900ae0494039819d032a312c6738c6f005e022c3f7885b10fe3f8c1a8412599c6024c65b8bc90012015c64681251792338c3738ce702de05fe3ab8355026f33c437588e2824b05bc7fa808b034631bc646816f08721f9c3f788f510b61ffc43f8fb719e2035637580f31fea043437f86cb0d92049466f40939792002402b807900ea024c03c8c8d06ee339c03a8c4b00121bbc6718057003a16840bf813701aa000c637827d07760ef411083270662103414883e1056e33b42ddc52d1f9e04f213ec34d06d609f4678437780f232340bc80091fea01d46258079191a1bbc6718057003a04de21c808b0fde216c43f8fb7027a33c4676836b07760ef411083f1081a0adc1f0832705fe31bc3c9859d01a9024e6258c8d0dde2f24671809311c5035601780f301aa022a049c16f0dde3fd40d18c6f01e6022c06a859d0b4e33c41b5813680133d3c004400b89961c12004ccd519c6015c5e480090126339c0c88377196e08cc0058c8d00e6338c3738bc90872015c00087ef0fda216c460887f104211e47fe859d069a059c23ac41d1ec5002e2d0800a86ef338c5e480930dde238a049ccd500ae0ddc03c8073196e312c7fa818b0dce08cc21c8f9b011e0a4414c87ef0fda33b442d88c10dd221fc410847901263ff42ce8cf1069a1d0c357879286ef3fd466a8057191a11d41bb8cb688eb05f4577437799aa32340be8ff50872015c03a8c4b01161fbc42d887f1f6e0d4609e8fe519e10c7e3c18ffe83bf0d3409d413d8dbe14b47a240d58fca23cc40287ef10b621fc3f388f50f9610e423c813d08ea1a6406a800c8013338c02b800900f201cc65b8cd5179208cc62581df19ce0c7c678816f00021fbc42d887f1fce3d1a0efc6e7046607940b78ff51f36023c14882990fde1fb4676885b11820d44374887f104233c47f680dd8d5e1d0a005c4391591002667181df035a015c66a8bc9191a16ec65b807518961bbc0b78439003a3fd425f860f0116337c3f387ef0fca23d442d88f310d621fc3fc88051f6e33c47dc81c306ee08ec662800900ea312c3778057069a086c09d800b01ba14b47de4377991a015c5e485bb196e01d462581c3087205bc7fa808b0fde216c43f8fb719e21f9447987f90fce23d443586ef003a3b3c67786c108a63f441bb800984420a44156800901c10dde03a837703921dc408f8aea9fa3323462581c3198a10844f78a0f1f97103c0e44fb998de3eb467786c10aea114a7d6c6c91d09077e5e48cd503be338a564c23315912bbe119808f1e6e2aba0efcc8d00ae16ec65b86ef03be339c38184518d961b2466f845119dd077e02b8c8d0b7632dc377816f08723fd404587e70fde1f943f488f510b623cc470886b10fe20144068fb719e21c0c35d86a10d96337c229856b03bd16ee11986e71e71077e646805700ea312c0e181df0b3a16ec0a081cb072a2bba0efc7930c260ddc3378665039a077c1d28aee95931b9c7e88aaf869e3ff207ac1a10086026a041c083179233a407a890788821bb425b8486914f07ac453459b808602622cbc5970c5e166a18fc069120d03d60418bc919d203d40b787050996339c04c8043030a31ba11ec6511cf1036e06d887881eb33a40418bc91e9e338c38284cb0986339c66f80f503320264009804318de))) (q (q (ReplayFast.packedGroup 6 0x1d5a401c0b91b4601ac4008099033232bc0d28e05033e321c3ea848d1d063ae48088825188920063e48d350faa12340358011005601140218d01190e1b1470684cb096e13247028de11bea15c422988691e0a33bc29180eb0566384a3e4c6bf1c1902e605c88031a023834035804501321f542468447099612dc26486cd1c0a37846fa8207041209dc1838c450a3613bc3e48c87032632bc2ea85a115091f2601c816f0ae23f543e4886e8fab02e403580a1013a00ac0228043008234046438c450d8a1f544008da3100708ac70686bf1a6920060d2828f1c0a32bc2b888251d0e114a3eac06b017202740228d010142383435f8d350456368c0d28e05093612446fa84c19d5e378205cc06b01721f546e48047098202723eac0b910e200ac02280431a02321c36287d50ffb132c70647d581423f7c0b7819b1b4632bc18880f3100607f205cc06b1c0a2d046438e0d0d7e34d48038dc9007a15c44388011008a01046808c450d8a4034050816f0172368c18881fd10261f26400811081731b142b8803d086e07941478caf01e6019441287fd0faa20043e4881510de07ec05c8454a01b01ac24684b708a640346f0487180d602742468870a00f011c261809c968301ac021809d091a21c46e484c31c1921c603588df1c1a1afc69a809d096e13242658de11c0a21c405485c310d240446438193195e17542d09007070e0e041a78b40a02300f42b8844f08a613a43628fb104ee3402438cdf5088e21c2807c4b1013940362e18868a017047c1fc90098ca606ea803c19f1b4540161598f6890e3311428d84ef1425148601f845303fa15ac438430d8fce1f9475980ef03fa07ec10a821707d60c3412084050fa2211c1ab451b8a3618c42904ea38dce01a414a85231d453f5601e8fd48b871b9c03480ef0b8608522c2c2bd1cb90dde2c2837682eb03cc0ba813a8eaf019c3ab5003876210b27ffc2fb06813ff612786b89feb225c7a24ff38d4e1cb2070c06101c13fbe11788d09fdb1ba47f84fe78d8e3c527f2c0a5199503860e180e09fc3194c7db4fd781e63eba7eac571089d3f4e0bd85a113d13f4635d8f149137105c1f047f786be05a205ec54b017a1fdc44d4fcf8de63a427e6c7b319993f1e32585169f8b161c2354fbf998e168c6684fbd852608527ddc3d507093b661498ed89543070c5504fb98392105420c821e9f6f0fd40dd4fb3807a175a7d2c9ff0392072c1ea8f9b8c5a06ea7ccc06f01393e5618081049ce739cc66c4f798ca606e27a7c66d03953d1e31a86869e7301bc7324f35913221b2799c66703953c6e2d08c8e9e2f163c71c4ef180e21212776c4e301693bae7cb800c9dcf13bc7834ee5815a14146764ee38d8e1bf2751cea319dd3b8632683f903793b6e32681b89db3037c7d282149d4721fc41182149ce733241178cba9ccb0ab472ec6f50445042e0858e5b90020032727c6fb0911034e06987cc8fdb397c3f6400984620022646c0671f752abe1198f38920b1e9c7734825830a209247dc70d1e3523d60f58ea291e70fbc72748eb887e3232470c0410131237e035809882ff01740bf48d3887e3efa468c069155d23363d38eea919714f477848c18ca639923d8c7a70f6107fe0f181fe83f3078c0fc41fd83c607f2226c4370899113e21b844e88ab10dc22a48bf871239720e2c1b1038908660f28218842707941094479887211e210ac1e5042922f620c8e5a90cf1e9c73947ad8f4e1eb23d7c7a70f5d213e433884e9017219c4054857919a215a446c8cd1195216e466888c8faf216c3eb47f790b61fda3f7c85b0fdd1f4e46087d29117237c445488591be2212441c8eb110520fe475883e90ab23ec42a47d191f61f42444c8fb111122de48288b6908b2414422489991c22262406c8e110191fce47a87f28f9323cc3e4469b91a61a6a45dc8d10d3518ae45d862a917322f431548b7916e18aa42bc8bf0c55215645c862a87a7215c1e947d190aa0f4a006c7d100191f3e3e7800c8f931f2400647d38fa600323ebc7d700193b2e3678fc49d6f1abc3974eab8dce01a474fc5251e893a3e3798482827b018c09e4e8d8c9a3d62735c5ff1f2939360348ffc8d2b126434a434b88820d2a113c1eb044d33ce0f58f3299e3111479a4cef80d23d1a676c4431dc133ae21f8ee299d310347354ce7887e3b6a671c6ef1db1094e0f68252844707ac111422183d60882273c44309cd08260f48208840b07a4102420783d2081a10fc1eb043d119e21f846688db10fc236448988821222182c1ef060915a62228568840707a41014469887e11a2232c43f08c9206603c881886a31bdc1a84cdf80f2400a35fc0750d7d335620b8eec998b01f47464cb7887e3ada646c50d08d131be1ef83dd06f9312e2b085ce9863050c014428f83323b92144c28907b20a3a5e4c10703552bbe25a8ea695d712ac7534ac980e23a4254fc07111c71bcc75345138da2144a46ac2ed113f392c177487588263932438c3070259172603785c890d707240e18a9e9047216c411435d86ba0f82429c04709823eca40cc1eb06f23a7a404c36b077920160f5836b0df20882112c1eb044a088c1ae8eaa8e6b194c39a47ff90ea23cc3f2808a8b9307ac2e445bd8dee16f23fdc8c50ff323ec44f475788721d5a3f6cef30c7204042b447cb84fe0bba3c1c07d1d1d) (ReplayFast.packedGroup 6 0x381400680351bc23834036803b091a1254248809b1bea37240c986cb08d623ac7e4403b9c0a003401a8de103be3834680803b0d8a1f5201dce0d1a0202f4036803b09821f246e480f9007e321c14088008077383468080bd017235b418387d903260664643834700761b240fe880f102a03bc75a88011b92130c7888efb1a6a384c03486e70e1520062b884528fb301b404c47c9817a01b42608dc9007e1f24140c8730fb207f404c819303320a023eac4c11b911f2601f84530ad615c464381930259130603690068503368c1888c8683bf3834022800d017a00d46f0806d017235b43fa86cd013a34d424684c91bea3a8c78a8e12817b01b405c8d6d017a3404022900f1b4608bc0ef40bd845208d47068d3519be368a01ac00d100638340368eac801b00346228041006a378403887d480cf0a0410140618a7a279201accaf00ce31a40068c450082381405e80351f3234d201ac5a100c2010405c8d6d0dce383401a887b10fe3e5c4118fef1b4602840b7819f1fae321a01ac5a108f200d424884339bea372436588ea817b38346578c6909921f246fa4067801a31140208caf1c0a02e46b6806b013a0264246816f00ce34d403288031bc21684373847910ee21fc74188231fde368c0cf8c8701e632340e08f67052208541148d011c1a10cc2618e151f663722033c06b001a3114020809d017a01ac2c28e13001a3114020809d091a02a46578e050172019c2d086df08f221dc7418e0d09861fd43778dc91a02088c362803f1e0e0ad427480cf01b70fec14340358b42125423c400d9c0a0034634803501b50a3e36281fb1cee114a06dc06b016e02e46b6809d008e01146e48d0105120964512849b092237d42608e0c806b00d405ec8031bc100d67028caf08de16842ea8e0d016e130c2648dc91bea146c2778a84801b32bc70280a7017a123400681c1006a036c021828f0131036e03080b91ada01c40378de11a6a1684373829301b611e2147c0d1017235b404a819f1f7207246d184211a6a10642078f4c806b034405b81c907aa06da006c0bd195e38141478097012a200464380f3006a0032400c0b91ada067c6d18f01046a08bc68081df9c1a1fd469a400d812a05bc0538061016e077c0e1890d1222003476d8fc91f2e281450085dd1f5d1fd637786cd0f9f3fec111820910ea081a0efc16f00c202e46b6819f1b46070c780890d122208bc3e68e0d1a6a201c37781df1ff50a3e05e8caf1c0a200c6f085d51fa504ee36c8208817b02f4050410d859e275a05ec0b91ada034405b8caf1c0a02f46438043033e368c21081c3027627e408683f3085a078e1ee828a821b02e46b68caf038610844fc810d1a0210447348202827707240e58f33081e19ac5338a710bc629ba086c0d1016e07c412c828914463f2c4f840bd82de02e46b680a7195e018405b80f3006a2f2405e8d010512078c12c891b01761fd43e740bd995e03cc70280450866027470a80710ae637842ea810d087216844a58e5a81730a3c69a806f017a04ec3ab8dc9017238142488e0d0217162c6f040b9817231a405e848d051e34d4037813b013a010462280a7008a34040f187571b9210dc050816f005620046438fdf0336368c657831100c203cc085413b817a12341478d3500de02e46348df50276381404e80a1008e01040cd8dc90a3631146578fb909de070c4fe413b817a12341478d35093638346e486ef1f1102f61478d351e72384c03780b918d202f46f08063027a14b443c8fa30276311405388128eaf011c25e809c82770a3c69a806f0082027409d84c91c1904ee1478d3500de1d5c05e80b9051e34d479c806f11c2010404e8c691c26378409e88771d0620046438dc9007a2bbc09d8caf0336381426685711076114a09dc0b918d20a3c69a8f391c2602f46f0813d10f63e5c4008c8701e604ea577c28f1a6a01bc1a68ffb0dde383209dc16f00c6070c09d40bd851e34d403780bd188a01043eac803013902f61478d35114e0d340378801190e02e463480a7006a02f42588e4f013a02842ce8047008a05bc0a98dc91a0232bc21b81e300c203cc775813e817b37d41478d350df601bc05e867315de381205ec801190e02e46348df5051e34d479c8e130a4e00d405380b7017a13a42778dc9008e12ac7e48466851f1ff47028b411002321c05c8c691c1a1f5403690071b9200f42b8828f099212dc6fa8de11d5621dc7418453089e1aec36284ef1a023114022901184ee081a147c7d500da2d0404e828f008a368c680822b14211f567068caf0faa200464387fd1c0a05dc0798b41017231a437385a103863232807c06d03320262588c42b1c311ff63fe8b10a01b01141014e87995e0e041a78a5896831234588c7051c1921c606a8dc89003200470281a110e20282483c06f013121c640087fd1c0920060218801195e209603681930131204e06f82911da63832401c4b71c19200609785db008602e463481c3100237d44018de10baa168470684c91f32028469a819f1b460e041a78b111e66155a401c8011bea010c038900e9003010c05c8c691c1a1f246f08071096e02723eacde100e2241a3e4c12f0bb611bc29285a10baa2a3205cc06b017237243abd0071c1902e603587d5091a02e46d187c91a6a200404c81a503323814657880310ee383425b8de10dce)) (q (ReplayFast.packedGroup 6 0x3461480031ada384c14b8059006a00b405387030fca04dc06f85270a5a1c042438df48e070034614808d011206440be81871c0a32bc643845101aa37842498dc88e03003461480031ada016401a8e130a5a1c046f08caf1d5a05f403e80891a6a1f9437080ef02fd1c062968de10d7f01ec75645758d8a3c1a172c6ed1e0104fe36181fc80071c1409f8d010d7e12340068c29000631140168575006a384c04687e71d06170c1728dc88b871b14773413f81e2170c376813e8d7f37d407884af027f378470986df001a30a40018c45005a15d401a808d1e561f9429680ef18d21afc09f45c38d9a1bfa172c4a91bc21b7c172443389761c02172c02d031109ee2708716844b0bec1bf410b88a206ba001c00d1852000c015803110263402001c003086615d401a8e13001a30a40858d350dc208943f2808f091a0abc6f086ed06961c0463486cd053234041728214844b384c37082251b4615d401a80ef09820854657829105320ba4634827704f601cc7af410b800610cc2ba80351c26003461486bf18d203c404787e51e0a04f40854575801a30a402e80591a6a1afc6344487895e378209fc739027d10ce0068c291e22063470242e5801a30a40188486855f00346148433092601346e440039bea00d4709800d185208946d182af1a6a1bbc35f8c6900b2149c17285751c0a064400087e70fca3a0c7828137027a378403e8ed30522037c0018ecf1c2a175c2ddc71d1b9115d60068c290d7e31a402c86ef006a384c0418dc9006602343f28f05027a1e1c6f042e5801a15d461442af9b4600d4709800d1852017437082e518d2149c14c8215103a20847d18fb501be000c1578089093a12840c38dc91c0a035464342e59c261b8401a8da3001a30a40c582e50aeb125c72d8de085cb275448b891501520034614805d1b462abc5088001195e1f9403980ef0b8608546f082910966039c0d781430e11089658880f11c26003461482ef04ee09ec680803105ca34d437786bf19be08946348caf10063782172c00d185203c417782771a0200c412a80351c260174370808d001a30a402e80310fce1f9475980ef03f2085c1838f38844b01f411242af8dc2017414c808d1e6e0852154c6df0313148c795413f842a34d201ace13001a30a4154802b1c1a03c401a8c45009a012c0248dc91a02321c116823704721b1469a8d6d1b461bbc35f8cdf18d232bc02c883b01160b943f38de11d06114c40085751c0a38542598e3a806b3834015800f001a30a401a8d6d046208ec11b8d351b4634043778cdf00a6013c3668ffb195e3724643834d00b605cc079808b0fce1f947418ef5027e16740c48df51d8a37842d08e05098a1c0a0c4c00d18521ffc1578de0806b3834015800f0022003461480351a6a08b41198d011b46014c0278dc9190e16ec6f081891bea06043ff4189806a34d436685bb1bc21b840068c2900ba3c447028189101e022c63487e70fca3a0c07785d71c2a0cdc075820505220b8c10c8f39869a0eda788c4c50e093c06257834a8b773bac0068c2900ba16ec0454eeb801a30a40b98189195e3ad62288e048b771f9c74182af9d5e3ab46fa84b309de3f547024035801a30a435f8ed318d20a4402c80a70b763784157808b0fca04dc01a42af801a30a45e4800d1852337c2288da303223812154ce13055231145a082ae9cb70034614876b0b16372424e8df49c9f00346148497092637d4646cf8b1b910abe0068c29055e38344868d01045a08e469a8da319be2f260bc8cae921b003461486cd0412081c1fb890d195e323469a82330462368c6b6826b1791323603c87f497932434657816f064a0f842128365077924360068c2902fa05cc6d18335190d0abe0068c29005a0abc6f0890d18d2016404587e70fca1fcc09b8e0d001a30a40538059179234041168d3500fa3b4c148803581be149c01a4bc98dda0034614802d0d9a081c12a80bf09d22bbc6e484ef1bea12bc3804aef895211a2486c00d185200b4706890d1ada1afc69a822d00ba08cc680808b1b461b343f382091d060cdc70a86ed0e061dac2598dc90bae38124a5c6fb04450abe0068c29101e31a4706800d185224346b686bf1a6a08b41198d011b461b34104820704ea09ac19283e1055e1094176490d801a30a411882371a6a340403a87f4901f00b417247ff8dbe017c01685230ffe3d12154ce13001a30a44078d01045a08dc11c80311c1a34d46b68da30d7e337c3778c69195e0aa413d822500fa3784219880390760b92219c00d1852123424b849308650b9602c880285530034614880f1a0208b469a82371ada383435f8c690472368c66f8caf1c2605e40e182e5055207240068c290472368c11b8d6d13a627c40f989f507660bba172ccdf195e003461481790d7e1bbc769822100fa3784634852d05ca0ec44f2483b801a05e4614480f801a30a44078d35046235b4706881384ee02e2407ce0d100f1b3480048038ffe04f2033c32f00cd02ee05380ba8ffb0fe40db47d9808a0272006c7fd00191f5601b825903f51f2601e831103f91306032834f042d0a3e36b8208850318b42e941df87ee28e205ec147020902e63668206807718cc34340359d5e37d2006ce05017235b400680351bc202f40ef8d01007600ac0238043008237246438c45092215c412c828e8077) (ReplayFast.packedGroup 6 0x2ee643800d185200bc0478da3027e34d4119825518d201640c380890fce3acc05d40f1990e0034614808f1b46061c09f8d35046600bc634805901e21a4404487e70fca3acc0778fbd042a35b414882eb04aa02ee05d81891a0102ee0068c29190e00bc09f8d35011e368c1198c6900b2061c04487e70fe602ea0c4c31103f103c60788e0c8177095413b80bb188903c60788df5062e35b4643800d1852023c6d1813f1a6a08cc0178c6908661f9407782ed05220622219c00d185201643814189827e34d40068c29046631a402c818904290c5e643800d1852023c6d18187027e34d4119802f18d2016414980891c1a1f940778fbd0313084c373834f1bc232bc25786be81e300346148c87005e04fc69a808f1b4608cc6348059030e02243f280ef0fce3a0c0018e0d0dd206246b682931f7a084c373834f1bc232bc2288e05094203c20c4ce0d001a30a4643802f027e34d40478da3046631a402c818701121f9407782ed05220854109834f195e062437384a11d6a37820c4c08f1b4604fc69a800d185208cc643802f18d201640c380890fca03bc3f38e0d05da0a44109834f195e000c3748f051d063aac6f084511c0a03c640085ba811f321c0478e0c81af1b640c4408f801a30a40478eeb1bc204fc69a880f1a0208b400186e9005e31a402c8e4f01ae0232047c13f1a6a0034614880f1a0208b40178c6900b2035c078808e861b12a477d40d781e2000c3f28f0501de1f9c741813f1a6a0034614880f1a0208b43748387005e0794634805917462e9418b8de108721b9c7558cef042a37d414880d70e861f3434f80f308660c343628dc8862f0c5c3c38e04862f0034614802f0a521aec36581db9002372209fc00d185231a402c8003090e35b4706813f1b461c0466f8841195e38540ed8c8702e61fc411b86c3062e022440881fc83b7383409f8da3090e35b40068c290576340411b81da8577013c0c841db9c1a04fc6d18701001a30a4634805903b620547da80f10119076e0018e0d027e368c4208e150d86337c6578701001a30a40fd81791006121c6b6800305a22aa415d8e0d027e368c66f8caf100621ac634413f9c1a00346148c69090e35b402c823b1026340401887030fd2203409f8caf02fa076a09fc00d1852062c03c8e0d001a30a42438d6d0476204c680803118d2016438187e71d6604fc70a86c91d06200c00186f503d61ffc1888c8701f21bf42468521188a0a2412c89d68a43163c0248dc90d8a1482409ce0d101f1f3c00148039c1a200c6e486cb0a51200e0b78e0d001a30a463484871ada0164001803310063854360880f1b461f3c680823701121f9c7418eb303fa0c5c64381a31c0a127c2eb480f801a30a4019800304761c0c3f38eb3027e1fc2401c8031c19076e0e1842103b5200e42080028ec31d84182458f809210fc2c78029018611b23ffc00d185208ec018805901121f9c759813f1c2a1b243f28f0503fa07e434886c504b2372462280351bea1bf43fac00d1852016424684a91d3e37823f8cd010f9f1b3478a471d80061dc478a86c91c291c2e36c80530f9d1c2602684668dc3129c7e245b98db2014c236452d815a33b2295c71304a514a678a8002890f000c15686f51c1a3c5419bcfa10007000c70642af81f20cd40964297809e0cfc1474295866e08220c4c05308d503862dc85b30c71037e2528486817f161c67540358d9612ec2434003817e000c6b680351c26003461480df1bc2017c0c4848d055e12642498c451c0a372414a87e70fca3acc07780e11a6a1bbc03a852b1a021f543618e3b1c290a5606a8c87001a30a4622802d030202220c4ce1301be378436f800d1852017c0018d6d006a0a5c6e486cb031234d414a8ea3042a37d441084bb1f6a121c046802d1889062614b8dc91c26037c6f086df001a30a405f8003006a01d42958d010a5200c40c48df48a57014c3fa45298d9612ec2438c451ada34041448259165d149e0288f16890f013447542979c26037c6f086df001a30a402f80031ada00d45d18ba500663cac04685290a56148c3f387e51d063acc0778f0501c211e469a88071a021b143ea84531e0e190c2ae84f9111622e20bfc00d1852128424e88711c0904de3658aee81c31b8438540df800635b470980bf05ca121a05fc0031ada384c0068c2918d20a5c06f8da3017e03bc09b817f1a6a337c65780e10a4e14b46fa8de100fa3aba05fc0df1b461c040068c29000635b402c80351c261f943f8808d01121c2462280a7017e321c77581731bc232bc36f852d19be3b6469a40bf8e123114246800d185202fc6e48493093e1c746f040bf8e021b2c028819108d234042748259017d1c26246800d18520abc6f08eeb190e01243ff8dc901aa381425086cb0e111ffe1578de1001a30a424f871d9c0a11445e44701801a30a40158031005e340464381918d9a04f619a820881bf003461480031ada00d470980df188a1c040158031006600bc6808dc9190e1b3406a8e05032204f43f28001091a1284384c8eb1be904f60068c2901de3c140bf813d1a6a378403e8eba8e03037c622800d1852000c6b68e1300b200d438187e70fca3acc0778f0502fe34d4377813d1bc21c046718d011c7604fc70a413d855e04f20bfc6e102fd04fe189813e8e03000c6b68e13095e121e3a48df481bf)))) (q (q (q (ReplayFast.packedGroup 6 0x6ec5088a4903460f943b8890d85be108c43087dd0f4a177c53d86630aa61a1a475c6470f5923461f4872111ad21c62b2810490d708b4686484b85be108a406c28510071b4c1044327901a200c1f983270b7520ee18e883f11fa1eb2401c3f31c42389453e865b14fe29e453a8641100520e67408f08906339543d4452187e60b8c290481d8ac2174240ac1070375204e33186070d11204626d8534901f3d1c28e42138d42084a193c1db0c9a06ec1f984110cca1f147ed87bf085e1d9407d832706ce0c12406c3bb13c1200e2a387210eda17bc3fa87a890030fcc2dd47ff9066212a3fac9010fe7223433a47f18c8a219a3eac3390ef11c763b685f50e071f6c3d443bb82de0fec0ea81d314fa299c3268e990cca06ec381826d08221f143df83e1085e0d8419383ba8e07075453e83fb03a616ec533470193f6074c4f046c38cce38f234bc6f709051a46737831c8baf0f7414345bb88221f14218458f8c8a1db43d64589825606ea2c2c411085d14a645085768a43103421844c18c9a3eda243c13506ad11de33185ff0d11114641a889488671f7447e43d38dee0c7a19fc85b12010cde36b8204862f1dbc3ed430d8fba1e9215dc76d1c050a5e63281c319550a4e47f888b09f1085e367877704271abc39641fb88160eb471441f98b121de20f0c04f04050776366820483b7193473c41b58c9a06f20c8c07b0909061e20583b1085d05fe36287d482fb27944ec80d913a505d60228206828306d431c40d380e638d2018c6e70429003607d830480130a7c41983d280072d040068c29000600240478d3500ba034c4098d01006202343f38eb31d0605040788e0d0952372436284530e3a07f20a0cde10282000c004808f1a6a1b9c5a0800d1852204c680803100ba034c068873717462e9404687e70fca3acc07781fb03fa393410a83eb05e6101412087d110620b4414f41419c1a3f44001413f8cca1efa078c07711c5034e0048003001a30a40478d35045a07e2047c0750b0900260068c29027e34d40478009045a03c40278d008013003461480d31b9200cc0478c6900b205d404687e71d0600240a0816f034606547028caf0bae070c70a81db08a61fa440685ef03b90506706813f1a6a00346148c6900b205d40698dc9006602343f280ef0282085c1a680090fce3acc04782bb1a020eec362830703f905060048175001a30a4634805901a63724019808d0fce3acc04786911c1a0aec68081fd060e0eec0068c2901a63724019817518d20164046813f1a6a383436e87e501de0d341098291066e1bfa004c175001a30a4634805901a63724019808d0fca03bc09f8d3502fe00241a6821305220a4c0be4009832205040048187039e19b40c34009811e05046d1816f032e38140048175001a30a4634805901a63724019808d0fd220343f38e830bae38540ed84530bde0e440f0400982ea00346148c6900b2034c6e48033011a05bc0bf87e501de04fc69a821300120a440bec2ed1ad905066d18175001a30a4634805901a63724019808d0fca3bd4077813f1a6a32bc468834f155e378436e8e0d0282368c09f8d35195e0d3c0068c2902fa064463481c9154105060b781c3035a0504259859d0905064600187b71c3105fe208817e830f023c07c8175001a30a4634805901a63724019808d0fca3c1409f8d3502c6059c03d859d1bc21b9c23c417f801a30a46d1818b083e05d4634805901a63724019808d0fd220340bf866f03c105fe0068c291b46062c4ea808f02fe00346148da302ea31a402c80d31b9200cc04687e71d06065c70285d71c2a076c2298191030d076e0698dc9011e1b1414b8d008323003461480d31b9200cc0ba8c6900b202343f38e830bae3854759808f0bde0e3452981fd067e34020c3c5ef0bbe298c0a98a9882ff368c09f8d3518d232bc1c081c9069e070c4fb4175801a30a40698dc91c1a12746fa849f1e223812069c08f00a203c40698e0501aa3832085c093104e0992078c08f027e34d40068c29045a08cc6808da303223832069c0d3188a023c70680351bea05fc078800d08ee30a2078ce0d0fca3c140698c45011e04fc69a8c6900061b2c01a8df502fe3aac1868de081a7034c70640dd8d520372069cc69001a30a4016808f00a204fc69a805901aa38140698de10dce126407884bb1bea1fd4292887f1e561fbc116808b121a3402078c6cb1df6000a069c6cb011e035400186e900a212a4235858301a618d4756848300f6174a069c08f0d960144254846b00061ba42c68669090502ee0258206811f321c0068c29011e368c0c3813f1a6a08cc0178c6900b202ec04487e501de034c7de82151ea235b2069cc69001a30a402c813f1a6a321c017808f1b4608cc0c380f11bea02240698caf0fce3a0c34886e71bc238342288e050942042c0ed40d38fca3bd407787e703ca13041a780f30d2e084c0698174821738340068c29190e00bc09f8d35011e368c1198c6900b2061c0788df501121f947828eab1bc212a44f0810b1b463a1c69a40f1990e0034614808f1b46061c09f8d35046600bc6348059011203c40fcc8131a01062636c8053040d03c63f38eb3001a30a40178003062207f470686c50dd2323205dc25501e2107c643800d1852023c6d18187027e34d4119802f18d2016404487e9107202ec6b6829305c1) (ReplayFast.packedGroup 6 0x2d7a82dc2fd0051416620d8f6294f71db453d501b8ca606fa3c7c78f2035162632983f90b1223040dd88bd0e6a415e08c8028a0a706ec82981bc9ffb39847fe83e08173012c05c505580ea3fea829c049019d41460de81bb00923d92827c3e1064a0a12826c6a10d3a1e4a81fc3f7207d412e0e681cf00e603aa824c09909a1411e01081689593135c56484cca08b01bc10f504388ae145a820c0af04a540fe143903d864a0f8281dc66d083a1f0a81cc12b037d40de1fb8653019a06fc19a8288a06b1d0435c501b8f161ae213dc6512035092e125827a9df7183c77d5033882a0f82808c04b202140c61fc8588a05f18dc28b502d87ee04ac06681be9c6b1c8471a502b816e06f2713c2471c4d40a6144828d048e0bb2813c11f07f206fa807c3f9037524d6391893494b318f452c473580221cd27e8c657201d394602f8fd086ff105c1bf4cef8ac23942044c02f0111170e1d08cee806f00dc2e147f781fe1fda2bac03f0ae900c603480309ec3127c7b045898ca21622370c0510dc1019e02580668b7b11042de5025881e3dca46bc3e911ad408e7218efca0430fd471040fb865a03ea80fc40f1e21407665b85130509406e0dd81bd01523a5280cc129037d2e8e1fd8ba2a02f1f1c777501587f23882809c2d71e19403e2ee8e56a00f052c20a837a91730fa42c7476180a2163417b45118a06144431c435b8d9e05ca1acc35b07960d62113c22703990f261e483c7117103ee07d876098ab00fc362845297572ec462a823118a12ea65d582291751313e6248c4f045a2eb2801c00f1d4d1f2636287c88507012c1414fef80f6173a7efc05315d93f5e3638fe71fab3c743e14fd382a606aa141c6d30506081a723c04515db09e472342958dae0a521a7c22b069e2bb27e8c4931e893f2e020809c9f8b18443038482929701f44a54fbd9056218a7dcc6f31fe13ece26487049f5f1bac3e14fa380be11e20b9c70d1e79022602d817301113e663a580069f133c1c797808c906f3acc41b487d80b605cc43e435386a60a6a7b6c6fb00fa1c2a7b3c6d10d9e1642424c84910c13d6e32880b10c713d360ab815d00513ce62b086010b253cde20a866b02be0732795c4150296072278bc66b029a072a788c66b029a0732780c0c9037d09a631b86350ba5098e13483c504c539463018efa94ef36d460884931b9925760eb895c8e03123c24e8bf283eb07d43808a7714cd16d62da8638974b15742f0857a93f73b74296863883eb29dc4fd81f5174a299a5b9c11f068d1df61f382cf16e50b1e367872f0d5e1df2161c2c707ba0b0a727c1211f912e2e1fc8e4e919b18fc3fa88cc96e709041324b4585b61d520faca7703ea39445a24b598aba22da5a2cb5917163b9c5b9876f07d61c8c77e88fd11fe20fc4158e71168939460fa89fb1dce100c5248a2507ca29fc7228e5086ff1e441bf4efb8242164a637cc6f05813bd60a881ac9dd70f9c16e8422914b10cc4524ee78c9a3922677c76f07de1c8c3d588fd11fe20fc4158cee9db302dc0838eda9d8b198c30386869d7710443e28ea29d6b1be41104eaf816e06da70cc64110cd29de70c89fb03ea3abc53f83f51c4229f45128a790cb619041f785ef0b1e240444686750a8629da757cb111c313aae31785d2962319341fa81bb08221f143328b11085d3a8e1f883b3085d3a7e12080d9053d137626e88fc86ff054c1bf4e878cca1a22738c3a119dd39be3b887a49cb7137c3d24e5587d607cc1d083229c9f047c0db4e478da6081a71dc0d908a30a7c22885349c3307d44fd89e103aa386271ac6470f5d042e120810a9c530b6c7384e1987ea29f432681db0376012420887c50cca049434487bf1dbe18e41bb85b51c2b03f4709c7630ad138363b7883a9c0b1d940064df587e210ba6f0c737086904963e2812498d302dc6344dc98126209c1304da380f2087a6b6c6d3040911de32484769a6b0fd47ad4d0189f2189c33a4cef85b607cc13083cf063532be1fa8c69820e06da597c63d0bde19d253dc5f50f4129662f7857a9423090416882649273191c466493587ce0b7447983cd11ad24ce21183cb0639243626d84f8914b177c3b687a0909715742ef85ac8fc3198c34547d78cca1f0a26fc7e111e11376450857a87a3086c7b643278816400a0fac9fb064e07d453343bb8ee60fb432185ef0f5a240444685470ce90e661cc884a85ef1b4423542f590ae24020fbc8450f0a22fa0fac3bb14b22e943808c6907f619340dd8e9714f21dc47128a750c8624d449c8b2f00ae0f9408389371266100c0d88caf07a20bdc17a890d0bb6181c0d08a7b0cbe15741ce857b113a229445b87e109be13741918a1103ea07dc3e687d70fce1a6c04586dd17fe38ec5fc490d87ca28441cc890c99c7390c3d64caf8ee228441cc83e5063a20f442f884a974b075c53e4a59974a075c52c8a7c991b0bcc3b9883a94b32e9452c8700990f19143d084330f5931a61fd864d0376047c5244a5994b20fdc3268e46988b1c84614c423105e1eba52cca59064e3ce219fc7af067e13d25e4c4db09e92e961938a66974719345974b418e4213d2597ce9903760124060811300512c460d1868895df0bcc41dc3ed10752abe36a846895531bd41104aa18c9a06ea52cc32714ce0e1c380840303ae3a5c53e8a5907f638943268a79075e)) (q (ReplayFast.packedGroup 6 0x40e24f0c5f70bf2278289ed0610375429e853913ca2bb36ec2498dd2a2b707b414350c9a1923d9205ec567017944ce89989f0a2b32f9c1198d0886871b243668342a2af08c469551558d9611aa8a9c5e50bde2c8a8a8c7dd0f45342e4ea81d513dd2fa66638d0b045a2fa2853d0a717b608bc5fc514fa29e2f641148bcaa29f08dc1188cb88a2f194c28b40bd85fa02f28a6c6410c7e2a228a5d03b083a0d440e6507ba0f6362a8a4c4170f85451e3688464a28b010c1a44ae38bf22b8a8a1c0710fb12b8e2f285ef15c540f6197903c91370bec44d5141a282450c115823917b5450e68d822d17f1450666c8cbb04662f3289fccf5182e08b4695513d9a1a2fac1198d40971f17942f78b8ea2771224894c6a90ad10b3689482cca24b0fe482dce6120b60f82596c65b116d0b3651b9125059a2cb289cc6a90d3a1dd289bc20d1a2d2a8e2fc85ef154544d650781d713dd44ce49c8a06859b0b345074b958c8218fc31e8b94963b17bc58e5063a0c607540ec89f8a0c7274c0eb89de8daf0d143ae86d720c544a68948a1d05b2282a898c5f90f4544be1c889dca25b195c2d4512b872e295a823c019208d44a616782d31411449e35a86ab0f2544961668a22a24715143aa477b8d6a1a8c3bd4d378ede083469b51218c3e219a14dc2410535441e0c48d6d1f0e146a567cf8703c206da552caa5159d3a4e1fa8e9297031ddc34e8eb090b321648838b8090b31dbc42c4cef8ca233ba593c6510379058e1fa8584804300840b14aa5964e2a9288fc6510b2500261208008a23b031c08e81b6a2370db41dc511786e6445a3ffc20d053a1ffc1ac50bb80d642ec07450bf802242fa88cc011001e03a284ad0ef2129039e02280988043008400d80e6a22f03fc822c7650609087e10f904500f2069a888c653023a444288ac3e907121fc4417c82f1e19406e0a8806b035940661fd901aa00f2b5404c4b7f8ca20fec063901890b31db45bf425787d6095c189830910b13cae80382ab1e55131e39184c6a2271c8c46b5111819206e282fc3e90f5d37e631a905e974b04245d244c78ede1eaa07ac4c701e91f46008802102590c3e41487d1061e09825cbcdf7042e37e25afcb5f172e1c945b14b5f8e422d7a887c7850bbe1e82886c021003603aa1abc38b06ad442e34f8776a213158c3c945998c9e18e42828598a20f1dc45cd51058f223f0a881c7670ace0c12181c30306f94406258809aa1ff1dcc3228109107543f61f68e34a117105c84550af882a42ba867c3df219d43ee15982ea8a570ae429548e991fa0e8c474485990b2240c3d542a18da60a8251cc24714720a1c02586cd04110a860228208853b0a841e6829ca1f31b2437f86a90eed43de3668288a0ab1bbc82a4eb59d6a2aa43e150f582860c12879c053027543c63648776a1df004c00d809885170a2c143804b051d43b625885d08683012c0248340a1d70f9c13050358e7e40d2849d0e52126033a874c3e704c9439e3a28d449eaf0b1416080751ead439600c800f019d10c623a841908620acc77750e387f202ea2bac48d0ae902ee08f80bb171543867cf809aa1b7436c2c750df8d521bfa86ec0710139436e2fa876d0fb5187e30f85aca1b31b343648346964f04d40988b26a1af1abc3538792909f213c47846f98df21e4a867c7b3219d43567be87aaa1a719a43e14c359a8632fc12f8c34a1a31b4c39750cf856e0df2866c6a70e5d432e0ad815500514326024804b068d431e16282bf218b1bd47fd50c38c9e3af2860c41d20d142fe00780eaa17b19b482550bb80220262295c0af0a552e662fa8b989e03194c1fc8f00890f1e142435057a0620fe4329900b11821cd482b900e81771b5c05d8340a17323dc2c746d786821b5c1a250b78c5215da85ac3ef04ca1ec67be87b0a0670bec81950b387de163a858c5770c5213d20b1c07302c542be335815f03a142b63c2855d0bbe04e42d64fa985d23ea25d6cbad18a608e462450ab8cda397a7d7c6e91f5d21ae664886b17d542a613b834095ab01ac03782be87a3053c1e84ab195622d1c1d48ad4a14b0fdc19290a4a14f08ec1188d1aa14b09cc1f050a3839a01cc0e750a187ee049c06381b6a13f02644708043036d427603681629fab3c547ea509b8082026a816c6512059426619583e0a12f136427c509580da05a2849c01302d142460378ffaa11f10647254e578bc2395a81cc6512071331675a8cc5043e01e42ea508d87d21eb2845c7910f851d063a08edca113106c3a082c10df240ea7b1c41d0cda3d8a843c3dd0519421639b87812075420e31785d0a10301342c94111883a19b4836410f82a211f42ea400582220014087507f8c5e18dc28f507d83de416a83dc4f31ae141e631d8e4898630524618507780d6027283ac7230482098280dc0cd20353e4630185611f212e1e17e8e4a81cb03945c350738f8e3fda838c5c10c29321e3b685f5190d3c060938f00a0df07c41a0506da0d22e2a835c4571e7141a60e780a92095088e03c8222a0cf19b471e5065839e02bc82550638eea0d12830c119024e00a25a1c3a507222d0a821c64f20852ac61d283a715612c1620084031609417e271904a9ec723d403a8f629f431a747d0505d87be0f647fe4aa595d204e45524b8781c600a2589c1cd1cc605a2567cacf170e04cc5894b5f8e46) (ReplayFast.packedGroup 6 0xe74555439987460e9c59c430380263e72013c75d0605007e1f28398802f007c00b8c9512a6110c3bd40258cca1eea00fc017192a254c4ae80271dde1f1c00bc6a3002e262c4a98027003e00948e2894301d23ba449089130e7231842aa8653019a39e2351c0171c4a0fcc35886a3003e009423a80eb0e5a0b8c35a8ce88347102c0d146ab875a3b0a0d1c3ad0449005e00b898b0346194c35541a3931615540d147318e62332c66d823b179d1cc63988bfb046e350a398cf13046a2fb2355c9532156242a21fce73087e08d41148d1a887f35041158d0c84a70ecc5b94017802e1a8c10391b904a62dcc4ac891d124e170c48b42538886094c3558027003e00941d88ffb087e10ac07482c28887009c81d866d2359094e20886b1004a094c17483f513620f82220c8670bca1fd221fc02708221f0489384110f79068e0d186b10d46110c21f8440864f0fd419342bb846a001a0d1cd5f0d621a8c39882bb034637a215dc2bb1317009c21a491392420364489497d800e458468449498c8a157408484dc927f08dc1148bda926332d465f8231178d1ad620786a3002e091c143903f041118661d88ce8888b18b42ec40a38766028a15dc9bf12a5009e01382bb192a1dec4a942bb888a0aec64a8948888b009c15d87b51cbe19fc3e341a39316264c39289c6804f24c435886a3088610fc01381a308831cbc28b41a3992a0fd420889310576110400b8445004a1ad430c861b0c2619a406781b7032e068c2ec87b3085d186664a86512042397c33486188d6b009c49882bb002e009406783f50d561a8c220843f0dfe24fc26881a1036d009e64a8027237a1552013c6b10d561d0c64a895307ea104415d80270d6a19a433687b512fa0a9c2aa83e1136e18548058187060926de810890a92fb1ed474949318d621aac64a893108221d0c17189b712fa26ea4dbc4110d621aac3a182e3136e19444ddce5f0f6a3a2a4dbc2bb192a0fec20886b10d561d0c171824707c226c449f861a9363009c35a83271cd20c124bec6530aa924c635886ab192a254c3e3897d12621d0a4becc950f8e0aec4a4c66d2156107432881cd1fee19b48e09070927f1aac3518441003e005c21f86ff209124c6290877ba38624c22a7c2e31e450aee4be854f192a254c21f844512163bec3bd8949192a254c2f786b10d461cb48dc8959127e0aea3bdcc9512a625f4485854f088a10fc77d86b10d4646f43298e251c921ed43bd872f129246746e5497d8cda46f42a78c950aaa465a216c3f50859153e64a8953233607d4855897d137e153c8cd89b10d621a8c21f8651237226ec3969177136d25f68cd81f50cda46f24b3c3e91c6925764be895d12cd25f60ec897ca38b150c4a1490b922607544854a758a8e29d28e1c1d7122547067fb91ad9c7a46b2893c669224d46fe43385f90fe946f63298e5ea37710441f051b98d461ad43bb90310ee90a4e29f84db052546de39c8e30a36b1dc472c490d8a7e24328d9c2d510d546c620d8706a34b0fc48d251af8e8640ea8d6c6ab0d6a1e4c8d5c41d1e2146a63b68ce2a34f10748254ce387d2338a721c3ed1c861fc28d2c2fb075a0d128d1c53d119939d61718e74a2ef1c848bb4d4d8f8a3a1a4c5c7210e46262a1b1c3631a99467e33185d085c30ecc7a5417f84b20b840bf4f23881a3c8a41bc64d0d110b8641b82e0a337005c00f848d013a466a6ebcdd7092636fa8cdc43f0882467c8cd915da2ba126424f8daca34319a431c44558922301201fc03f08a9467e24686ab0d46467c37e8c16a33f1a8c355848d08824684248919ea3431a8c355848d087e1bf4602519f8dfa302a8cec9590e46247264ac64d1929466e24686ab0d461bf28ccc41903991d4e16a8752a32f10fc22084cd1abf1aac35186fe937f150c2a389be992b199472f4005830600121b1cd5f0b4e32521aec36306b945968b28beaa32b0fbc39186410f5d464e1fa827aa323011c71c518f8b262abc2ca43fd87fa1a228c6d0ef025904f6027813c927f2564390893ea317418c4f58a7103a62812157c04f055d462603d85bf094e1212046c02d01191af62df8190889b1af42b784ed0899461e06b854d0b711f6603787d8a30b1b54719422786d2089a8c1c7250e462a228c0c3f5036d45fe333840f039911563628454a26b44d450c45738ae62cea8bec277031145ee02e8231011945e613b80b89beb10346fa4bbd97ee05ec5de41ff807e07fa8bbcde51be615bc6db4dcb9b96385a789c23b0472332a22acf1308a929d62a48a749b97381c2b78dca966b1c9459a502387ca0b7439190229ecf19340df4e338c9217fc719457f9ece15fc3965175872a1e928b9cf0b211913ae2f7876d0c8e1e9c2ae8657165e230c46287f91c5a15dc3d687a9078e13ac45b5171883219b423a81cd028603928b7c8dd119123be1c48422915f22bc477514f8dda120a26ec7f10ee61372101c203040a003c34e8ffaa15b197c8564efb8ca23bea738c3eb1ce10d261fc906120fa0d225f4d14f17d125f60ea897ca2db0fbc3d6516b847608d45e640bd822a02f2684cbe7045a3422236c6d508d945a649c8a22891301ec24451679032173a38bc22d1a4d09461288716a2cb352c2498d4ea2c7457460b5157a2ae305a8b0c229046e2f5a8adc1e922b53d2e1f88f4aa2bf02bc1f0503987f2))) (q (q (ReplayFast.packedGroup 6 0xe3455f49b780d212447f18fd918a926c633386b7039926ae2859146932f168c2cf8c989327264c5fb822d19ad264e11582331795262e65c82391a31261e014812d01822c9a4c1c2470591254e1ed8e6692873264650859f19351c3e367870f0309005600a8bda92770054625470d802a1c323c4c0150f1124ce00a8e92924f00546af4915802a3e7213dc01504f5234e00a8e62802f005400b4851802a2ce23c7c01515d51dde00a8aac869300541a446b9802a26ea35bc015136d1ace00a89b08d5b00544c946a5802a262a2c4c0150b11039600a80e484fb00543c741ed802a250a0f5c015124d07a600a8952834b00544694185802a1ae2014c01500510196032885081b7014c14a401581b600545da83bf030a07b444d80db002a2ed413e418581b62ed41de8015802a036e0c281eb122a07a45df4015802a06143598fa2802b24545da801505b6260a00ac6a50d6e1ddc00a8915030a1ab40f681e91356265c0d286e51266333c0f980db130d069600a89ab0d4a1adc3bb8933030a359200ac915030a07ac0f48015176e21aa00ec62d039900560cf81a5083e24ec00e87c70cca193476d86871f96153400a4955975208c411b8c46928b08bc11a8bc2927724540c286ad0d4a2eca499c76f132d24b63268ec49253192430b49239a5e30741168cf8923f1c8c2a186411c6124660f78ed92069243e3938f7f12711f063918e308d2319043fa87f08b0b0e948d4402387ee226a00ac64d002a008c0dd90091db5109e20d87c0884b23f4481883f10ca24ca0f7c39d07d2235c77e83cb0d2106160f78185125a10942138e60830b07bc1c382cb030a0ffc20084031252247c48784751fba19b4159836d1db906164aa83e90846217c716895507d238d449d8e2512321c8c82f8645128a40c44918955030a432c3239071123107be2c282ef07f6161417686ad0d4a1adc0f7841b12b916162c284291a6516168bb83f10b0945de48a89230d5a1a9437f83a11b3d3e8e1fc811f1f462e2a0c2c955124606148b3c39d19c5229e45391669f2718147c9437584022aaa1b7c37506de0f828b8c6ed1f3701ec74841c79f360732010c073038e00828afc6d90279071e07581c722bd4586252834aa2b7161c0dd514b815a1404676513d8cd215841d58ceea24f19043b78f0b10cd4496234846b2227142427e8f2ca20b004c0078168a1d30a24879851aa1a719a486950cf882e433a5abc5dd16ad115624c8454889b126c22650d382a6441283ac2d120e9336e3248cda904b010c4124b558bfe2d52355c40b0d55077e32481de855f065415741ff8d8a07fa4acc3dd12b1092e394824a953f12c454f430f87d60c3a12bc25f04ad2c4e8518b128b13402c2c45093a08e424a556c3f91559131e1f584c6a1970b748894487872e121a83ac3ef20e942ae336914aa033048480c50918f8e335283ed0691c9d260e4c182cb0d6534ce0f681ef2375260e5da898705be260a5d9c6ff03d62ecc6b382291a6524c64988229046e2f52838ce2512751f0633287c098c3036439c853f18c13aae75586848f271e4c7fb50618e72114282ec6450eda0b5c671505b8c8a1db42ef9172a0af0bcc87f4cfd8bda1e143d04cdb8cc617fc3424c758f021e7a5dac411176931ae2be83aa977f10fc5dbc6ad0d4a1bfa5dac3f51cc12ece0f48cfc84b3336c6a18259187d063e4988be1045a340a0c2c9550ede248a0bdc17b030a06340c78bb482f705ec5fb8183176d05ee0c5818118e905c60bd817102f20604635417182f62edc0b88bbe82f706140c6817b176541260c58179193540d647f89031056219487483cd084540261fd80ce901f192c40746b38d661a9471283fb0e5a456a7fec54d0d093e8e00a80232012033a1abc2f306ad204629f88109f3b039423a47978f2e36443ca8da08f2f1e5c3cc8e029f13460c513872114613d562a189e49e9b0b140b982be9e7b27fc29e89fc9c7f04e41c68785080e38fa1a2c2fb075e0d12797c7a70c8a2152791c4191ee53c4e07c81ba9d2b19b48d34e938832357a745c2cf1e193a1e321844909f539ce7408b2e9cc70fd432681b51cc606ea13dc1cf214609ea3c4c78d0f121ae2731d17f17b6409272fc6650f8a10443df4dcb8cce22f26afc6671ee6005c0e64d098c9a3a1a01bc49d006d32563738fa31e5245ea625c097012a00a2618c033093a01747c44bdb8152012400b4ba3839e0f540de4b7d80ee1212386c70d0de61ae25b9c41d1cc52d5e2ae86570b552d563318c4a81a7226c3c94017802e034a59cc01723252bae00b9170955b005c89e4349802e0d22555c01720f9271e00b905a937f005c89249bb802e41824dbc017219526c600b8c309327005c81a498b802e415a2c4c0170b11039600b80e492bb005c7fe4959802e41723c7c0170f1d09ee00b827a82e7005c0b9435b802e0d6a4a9c0171745250e00b8f4c924f005c74a4921802e3d5248ec0171e791ae600b86b88053005c01449179d4e1a9c2734833880220cc4318422922701c4575490b85ee147423347bd8b0e3b023ddc55d09bb191426e477b808e119a397c72f0e461c845aa472f96fa1c945ab46b58d8e1cba046c6ef212100de01b8f2f01191ac624f81f48d470f540dd41df8ac217fc2c841898822434a09dc0530312077c09d444383e6098a1ccc399155a) (ReplayFast.packedGroup 6 0xbd4727431792ae251c8058317124914de20c80e503910c5e3228b4085eb030c3598fdc83470bd40418973034619044ba41a3810625cc21c843d03461e0489688ab118e195c33a854312d9068e4ba87a70b3a068c4b18537025e059c20e83168a6f1e9c04189730cae10f421c87df0b5604e429b41a38f4e020c4b98657087a10ec20b8317025e16a44ad81b103ae215c4b289010346219c4b047df887a10ec4548855036214de7ee895a862f020c4b98657087a10e421d85ab062e22b40d887df12b619b481d81cf0e6e034429b896c878f0f1c45b42f585ea1fe40ea81d9110a244227dc72709f522164978947110319b42bc47f9810625422dcc1eb1f9115e61fa840f04f50d26207801d1f6d0bd617a891101060d247ee847500e615e44e888a10c8a2d043b688fd133e1ea43528721138515e6041812b13a10d2631e81d90cae15ac2ce8437087a10e47ee8475025e2d5c45488ab0ff2231c2bc85770cea041c0c081090ed224bc041843723023edc30a86530692151c4ce4349815201cc8d29105069216e44708c028b5304bc7ee4533841a0d6217ac5a9010607544e840838a66020c17a88810f8a2c4430b8d0891031f14684864d024a12b633b864d1f6e076c21a914b06ed020e25688810a72020c49e864b024912b64408083095a17fc2ed82f50c9a076c7db80b7020e22142a289b4910b10dc21e843b0c8615e4451888b09f61c844c848819102228c44284ad0bb60bd421b8439094624da440c4ad0bfe251c041864d1f6e041c25685db086e10f42bc864512ad04ae21b843d1391020e041812b05ea26842a089a4810704ac4d2812b110225ec25682f5083a25dc7ee85c101063fda440c4ad025617fc4d385db0362198429489ac8dfb13840c244ad8cc619342564533825624ba256c68902561f144974317887a10e44ca412b825612b449e412b825626242fd8909025626242f485f3129a266c4a3412b92ae14cc18b89c102560e9c1ce88ed124914ce4c4866505ea10744bb85331dde1bf4041854112811bf621b84391ba636ac3658faf0df9020e332843708721a0c6d480831b9914ce4c4847501a21cdc4a08439087615046238533111e22024bbc47501e242aa041cfaf01050c5e712831691db402c818896e825727042018e251312192c33289770ede23b43d1878112f2218c46e897f05ba1c8c3a787370f860f540dd8aad025624924bfc9852062263a4bcc4031c4a3bac0e989852016257a476ce25131223b4478888510ca311c775898c92ef0fa421b84390f4a239c47688f11c5a221443288f909461d2c211431792ee26044e0897f206225e4263839d062d266e89e8e4e93130bd40fa84751fba01cc25689af1c4a1a944c489b916ba266c16e876f0e46131c1ce81ef206a041c05b8f7887fb192c1fe8686988f10dc21c854109452f6e0268e38979703c42ea4bc38906121434e800f08d12efe23481de976f01ec753493387f63a6406081bb018e24ca5a0c437087a1fc43b98f20955b251c4e08956895b12b44ab49b38c9a0fec74c80c10376031c4d4c41d124d264617a89b90a8a10dc21d84f509ee1c9405b8e99132112b617a843708761c8432383e91c6a23fc44584ad09e914be29f852e895b151429f89b2867f0b5c39c890485eb0bd42a68539095a10dc21d893d12ae0fa4323833e934719341fd8e99002a06ea17ac2f512ad0cfe390833e93330af41c2437f85f60ebc1bf42f585ea244433384ad0efe251c4e085f50bbe24248d5894c932b2ab445485aa8cab24e439388ff111613ea256c2f5095a19544bd864d1d1a26b47c985db0c16184423a8fdd1352269c4b2894913320fe48078015036919563268124895b153429c82f50caa1f146848437087212e42568db28cab199421b8439087626b44d189a512f6191c390841d09ea221c445888f11fe1934851847501a214cc39c899501c6219c3bb899885eb195417a8d088b53197c0d8843d0876178479788a90b5119563e2865503a624ba4dec64b1ff919564ab865505ea26f43328bb2937b2edc4de89c5928214fc49e49bd836210f421d8b41134626f44b59021138a251c7978890976f19844b68b1113492d063d381b1086e10f421d8647116e221c5a0465592ae0fa417a843708762edc32a861d0cc22ecc4de8e350e4223fc44584f50a7219343434bb792ae0bd43328bb313960fa43d381b1087a10ec45b88f71c6a24f25dac8b721712ece3258e9a97531e442ea49cb8c8e24f24e2c4390876378429749c1886e10f4315c76d0c8a3c8445c42f58bb6181430586110c560bd2294c6450a5118ae302860b0c561fe44e585db0cbe074c5d4863b138a27344d38647176627024e2c63b036210f421d8f2f0c8626b44e28bb38a9a04925d4c65f03a61fe40d88437087a2ab43d389cd135a15e408384c09397176c21b843d1396273c4e4c76d0c8a15da315c6050bb622a4315861d0b522532315c60b0c0a18ac330865f139118ae45485db036216a44e589cf0a5310dc21e843b0f4e1db4294862a8b5310f421c81330b550bd60d8843d087210ec4b8896f0cbe2ea445485a90f02397c4b289750f4e22e432282f4975306c421e843b1e5e25d259cc66b1039244e37b8912964f09c481e4aeb8dde061255fc36906d609a23acc4fd0eb23b02556c43b087a21524ddc391072e)) (q (ReplayFast.packedGroup 6 0x24be1fd911c924b2c2c3b98b22923f44443c7491b9efa23ca3e9c4fb1cf50ba632d82e885c30b8c17040838fa6020a48cc3a10f49244e879851e84d709ac13a83e092234114487c6a90d5e46ba484c11f035523e608e80c7230123b6050914091a3191482f48cf82d2424c07c8eda917719344994083810622ea456c083119d1a6e041869a8fa7020c3e947cd81061f32349c40d07e6091c3498ce891571c246758eda8c470fe4455430f9c5a1e9c82f88f90c460c3a442cb8710ea05a2417d105138d1ffe32c8adc8f170fbc48f45e3a0961cd42aa44338bf20e8c893442f872644da174c659164108863288e22830f0bec7954149830e052411089b3153108862f18149030e10cc165840f07e60b8c50b8a3f044240948bf80d1025e10d472f87c50e6e1e04217838705d100fe68d8faf0dfe1b1c36486cb0d9a34746908d13196a1c843b7876d007d08860a484331532061c3368a9b0c820b2c7128579044119c62a3876d10610ba61b687ff14c1052654d818708660b2c51683ef05d229bc175872302922a646e58f2321f6038c3c5903b13d21e041d38c87152640c42dc8a51016e40d426345bb8c8a46a2218c76f22cd0ba654d85bb0f8a28b4442818708660fc421882e88b7728b454d87231532465447f88dd08660b2c54685430ea9166672a83a11cb5061e2cc8a0308660b2c54d85bb030e29bc0eb840315323b9c7128a5111a22a120c3c5bb1536166421982cb07e60b8c0c38a990c824084712822195262a143b687210a8e20c20c3ca3f142e3aec21a8e5f0f8a2944378818714c208847588d368b772a6c2cc8a03145a16ec53781d708062a6477390cb14a116ee54d8a2d07de16645018b1120422a64549865b0b1e24044468b2f110a2c4454c900b105d166650189e903a607545378a99095b13040ed864d0cca10d472f87c5024a34248a584ad1c2a18e2219c5bb14de10cc54d85991dce29441ce85bb14de2a6c2cc84330f16280c2018ee714a2432c5168e97152619c472145998b7629bc21989e903a6280c333864d083a3f7423a90a3134628b44568a611626441482383ff071e18dc493877705ba3b6c52890231c863d943b48599152522b621985bb14de27a40e98a0308ea3f744d18a2d07d222ac1fc83a714a20b7439184c70ede2462455c64d036a06ec0248801882a26c40548f728b7710cc2dd880107e22a6c516888594a2170c50b4433953210cc2f1ca6f153605260eb8a0303b227a43368e3d14c2178c51f8fdd028619041f488ab145a0904167888514a244541c48a931e1a393c0a4885f016e2a1441487270ef922ae3368e3d14c2178c7ee8475083a0fec74b8a9311462944454c77305e60e2441d810720d206da451d0a1171602a435944339532104454d8641085a228c81083271cd22a4c5308a511e62285c2f78867086645d2451c38707ea104454c89e903aa280c33684751fba15e48518a930fee0f844518a2d0a560fbc81d8781190d228e05781d5140619b4123904a910b2e2c80580b7121e2a1242bce2d098d20be542853d15191e2e2f18a3f0cda38f453083ff15360e443c583e92026217c4318e2d11ba38d454283fd151a150470e478b8c1a417454945e395361e2c2f1866d1c7a0e44530478b8ede1db452890311525178e3368e3d14c20ffc3c785e319c619c616f8a168bef158c87845e39536191c8888a84887b1bdc21e45958daa11922b2c6ed0952120a21ece91091601dc7a74437882e1e2c3e141a3a07615843368f4f0346174a1e4c73908123a7a095c40f0cd616547fc40838106254409583c9086e10f227dc0c3019200a221ec5ef139905267ee84750292393c88889151ed110ee71083d51e2110de1e4812b086e17944e74437886e176c21e8cef08be10ec0a881470052158432886690c7202b4727443d8bee26e221dccef024219a47e1881d122606a221bc5f912e90f260958437087619041e485650ca240c42fc8961087a17dc2f288671f9206ec4b4897111fe02dc1fd906b1116257c27d896a887b159481886410f4e176c21e843b12c217dc2f2886712d225c447b811b12b606c459645658bf220ba1e4c12b079217bc4a343c982560f240b78e4f127a44f44a685e30ac90f2633986710c821c841e4456590ae242449b8457204238848888e4f1df624bc1ea80c30c6615940eb8029214624421e4c437087a10ec27a888b11fe0f243d74857929a17744a3411b8cd6158408d81290d323d6c0f6802908fa2ce234cc66b0ac219440e58ba30d3207b2417c5ef12dd1fe673d80151f6d14a632885610a51068e2ec860101e104ae0d1812b12ad195605b8cae8b2b00540e645298c021652095c12b129910e632c91a282571fe409581d70cb606c4497852907ea07544a38e21121104ae3fc89110c8210dc21d8fdd08ea04ac05b80a903da0324063893d0caa246a095c43902563f244a344398cd2107485184751fba005409589470ac23d6c0f5412b88ea03444e0812b125e227473d888f1282271421c47df8f0241ca2d5d0691cf516a649c82cf105d10e621c843b0cb214c218bc5430ce9068e0d1831712ae272c2d487f90cae24f42d58437087619d446688c5123622241fd8eaf09ed16ae29e89408b53255c090811f1396251c5a08924862f068c3fc8317204216a40eb892e8b530c5c48882f5a222) (ReplayFast.packedGroup 6 0x262675083d3070125964b29159047626224c0c9811326262a236c04708d92036171824707e6203473a499b8d3a3fca4cad07f0b9d26466ab8de9131f1d1c6f5498d8c8218fc56d4989845e2f5a4c2d0a9036d26064c98bd892ff01b484f497ba2060f824bcc4cd008e13524bac62f205d25ce37b86eb09a925c62b085cf00f63f024b7c791070103c63c880f092db032c874445f88be134a4b5c5430a8e2a024b4c65b0cb227fa048c247012125965fa8d17046234f24b1ca910a7a2a224b0d12f13bd24ae1d3912a9243196440849138d3a1a8434f83051ded232e1fd81ba81e3175481d80f11e9d22a638888398162139a0b0c161137620e20b0c9bb115105660b08159005122b632d8b1a91530e9c1ce8abc9077023c3b14839959a0e8c5b7483197222dec3b68b78900717e44e9406180c2278a3edc7db19dd0a0631782808a533ce47bb85288fb72abc7c8479d8bde28023b2c5ef0bf2279a3b1c2fb07091ca6395872903091d8640189128e7b12fc262851a8e7714643b0851c8d331db42bd41ed818207b2338c9170c7107b606381ec8a630544298465581821d922f1c1510ba201c40d443dd80e24402110c3dd2146248210bc66b0832073c0e6815701c9043e304810e8427150c4ff40b5816a0fec7128213048e085c831840d19d20e1c27a822103aa27b431f90630ada279c328903107c23edc22582f10bc5088605a82171c4a13d42a38e2507f608842ec903113e9178e0838e0c842f0fec7108213048e389405a866f0bc6103417182e1042e19a42aa85d90cb619c434c86551506293c3b785471bd91a6654485471e6237b2338cfd7147119562b68a4b150217bc2a186908adb17bc2b645e387f6388471285e303ae29b453485ef0ada29ca2f1c3fb1c42389405a85d993fa28042f785d88a63051c01442139c4a0fec05a821309ea14c481885e303aa279c2f7856d13d9178e71284f507f62a8c50085d9940e15b62a3863f0eda1c8478488fd11fe2404450888b111a19d4313862509f231a452c4531816a084c71284f50896151c05a8e2509ea18fc33482210cb607544f688670e4223fc480888b111a2cbc4f385610ca2388c31c80b7212d088631f8a0713a614c443387210c4e189447e88ff1142222c3b184f9140202dc110455f93e607544ec4531940e46fc4e944f593c607544fe444b93b60eee0ea89f48427084c71283fb204223e45ca83bb1c92047c1d980bd171618bc31680c100520cac0a88909034e176c03580710bb21e0436b83db1cd209dc53a82530ed2112c33a88c70fba1e72225c65b0cb23e921ddc0b5042613d432d90211c4a112c51e8a3b14860eec519444b842638948108b950a622a5c5418f310a8e1c842258a148a6302d410984f50cb638942988a8914aa17bc3b88547165e286c463830d87420c32298c0b5042613d432d90211c4a14c452585470e423cc441c8b2e8a6338943b987f111fa1f7429886730a8e2464509453184261fc4480888d016a13d432d8b2e89eb408450089f50ee227cc71289fd172a281c2a3872113de112e16a8830885f051c08981aa8657182419543c787421f6a1c4c92107c10cae014893b1de9084e1fd80b520c638847128b95125e084c05e8b8b016e0304014832b03ae28044fe8a070eda4234480888d13fe0cb632c853d165d0cae02b8b950b3a28dc4958a6914da27e453987a714d6196c0d880d90a7a136c59788c3118a223c45b88890a6a14c42af88cb0e7a1cec2258449115a21dc23c421387f602d48318e210426075c50089f50bde38944fe8a0713fe0a3632c853d0d21084e1fd80b520c638847128a6d0bde27e432d8a4714da29a4539869102bb14f453540b58cd63cdc1fd8e25016a106412381cf039a038c0f680c7214206dc027828d07c2084c00640b5816a19ac20781cd02ae15e47fc901f1c4a3cdc33783c7065629945218a891ec6151c1c4815d0bc610bc50d432ba03e19ac2bc83c7081e07340ab90a31c4a2e547fc83fb1e6e19bc1c4815d20d210b48c082cb1ec6178c010832d06563d7c38c84f5147a297c5418a150a8e10ba27ac67114b62a042a183970eda36321e3ce25172a278c4f689e70a8e1c842f7876d0f5223f447f89011142222c4468b2f0c4e189427c86550af50e2620790a307f603ac8348011130e46020aec66b081e07340ab90a3214224848348ed5230102d68d58e2507f63cdc33583c703b2278c4ee863f016a10747ee90a304f627b44f3815d13b6279401090690cb214f40db832b1ebe1c64739905e82bb107413d89e7115227b205acf3713ba0fec33581cf03961a641ee815702ba279c05a8029018e42844f681b713b61dcc08382f3071220ea1e3ce2507f63cdc33589df14ae29a431f8961083a3f74851827b14e629b43d3895f0be2291c834802114d606dc19586590a7a136c7af86750e32230c46288891c5a13d478487af0ada0f1a4b0cf3714ae19ac0e781cb0d320f7453680b503da4284539895f148d02d606080b50c62388a4afc38b20ad1a665bf869892b7006c007812c92af010c8c6495195c62e64574494d8a9a251e22b860b099d25062f98e6e927b0c047ed4765818e00a23b1c7710212296237cc763020215a21b8c3710eca1be20e3c1430226071a49bc92f0f1d0a2e3508eb6842f085c14549338c222eca27bc44909ed))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ccc4eb8fdd08ea01cc46484e513b2038c1f48e3511fe222c41587210c8e19343bb86b711e624341e688d715891ade3268777016e3b6c2dc89db020e3cc40f744e587d238d447f882b0e422324148840109ca1df483a82eb016e2e740da82570d6d20a649c8a10863327ac18c89e313be274c32389c111fe222c464898f0806235c4ed83f9036a02dc29dc90d13c90c6656d831913d513de32184db0a7613da18ccad7154e0c641fc8acb15760b741f38403131e0e7457084230a7e29844314319954e06d405b864d03762aec201898f15c214fc18c8acb20622b9c321890d1112236452c4319820e0b741f3839d0846217c414883d06322aca49ccfbd0b51249629f86611405216e42d848292433ba47ab9119101923d613e87c291930b744eb48ad9b6a378c24f8c10910b0efc51f83bc90b72df43798ea1058520de26b86ed099d16d61cc83a11f0912b63e28e5f0cca10d432681db095a20dc092914b0b691d4e1fd80908d6f0fe44ed41278caa3a62010c02b0292195c1a08127004213d47ee903114b62a24541812f0f0a0e5c72b88af14f51a4e42488be8bcf1e1489341278042179c0ec847506820fe417d9033015e29a435b83ad024d0d062f381d90cda00840158149149629a454485e10af22a0a093c341024d179e01084f48bb31c8c8ca8f7d088506fe35c81be8af71dcc5d24359871e0d62010c1d90041112e336841d20c908f61fd89dc82370eb47ff40218056008411e844b0292179c32b847501a218fc337815d0cea230c462888f1c5a046c4908737202d112e336802b0cde112c2f385790e6618547c485470cde15546f2444b8056052211ec02b03aa008411e8b170bce195c4e18a38847b0754015823d0bce112c81883f10cae17642a3857a8bb32bf42b68af8889700ac11e86570bce075422585470bce195c0ea857b8c7e19d446688c911ba1c945a28af0889718fc57e8a6f15e508f60ea83f5047a40c44f0423d83aa2bec3928547165224e447e8901114217e4446863f0cea216c31280b7230208f40838b23124a15ea07fc135026627da010c02101fe40c45368a73005627140a440ff8042075401583fb0292291c4fc841d0cda09ec53985e114d900860ea802b0cde10441f98693004240c48508ae30c2a05242ec866d1fba428c8238885137e23d435c8aab23023f6c138909517d2286c50a854709d500861f9841103aa052432b85e7089619b423a8fdd214605a407f809100411a4e1f981d50d2640c485080230bb2092435b469387e610440ea863f0056052432b85e7089619b47ee827b0a8e1a4c33a8a17115a13ac3a98a14889718fc2258a0714df151c3fa90fc93c32ca42b68b2293bb1074336827a938b057427548ad9486286c3a9c3a90ea51d961d18a468d6f1adc7ee4753918e1f7446488dd0ea62ad4898424d849a28fa18cc3e505b207cc87583cf0631186e40b812c8b5b04d43c285ac8be32774464444385b6110a08dcb8d12722d6a015c02b0236278a15ec6591159046e0ec80ad005629a2056c02b13c600ac27a89c50cd627842bc8a8912d62a0454191950cb217c43fa402b92d602b408d8217005611d420c866b039a428c33780b50aaa16743998f891bee1f1c2bc83f50eca379430d85c10b7e123476e8dcf05660af46ac8d29192a427c609424f9152093c27348038e6e2692056c0ad1006274a056d0630cb6200c05a89d70a8e27b41fa88cd0eca1584328823d20a602b48d04a6191ba29665a28ab2900702d40ea906313e20fd48c188030bb244cc2a3823d120202dc42d4a51a2d229ca51fc4131e81093e12782c094732c644668af4873f0e641cf8f84945b15b458f49dd91ba2d123c5c5471199046e08d80b5147627148a68a8907de3e24168896b236e2a02202c73905a21e2a08dc66902360fd44ee8579080a285e521856d1479101608d80b513ba3fe40688f370cd215e41fa8a17048228b453282d1080a2a442a3865909b64182516c11b016a0fd44ee86690af2285c3b284390ada2a2a50bca310ada28aa4eec11b07ea02d42af8a1713ae27b412083ef0e4e0b448ca88ff105615b413289dd13cd285e0ea89f11006281c21c89fe94070b44120840909b61ce471d485b8c7e223442d8d0093d328c45108a1f12be28aa4f0c66b0af22e524eec0b704791c5638a84e693a31bd4111498f8e421c9455d47158e2a0f824aac955189d252e4a58cc492931d2c4c740f182be03c219dc33b213124261d989088bc317844a449cf80d623824e6c2e31e95272e6748247081a0b8c1f9904e84af1e9c12b49c987ce40d24e3c39719f90aa624b82a8938b02d451349c3938607542a38b1493872b4429e8ad293831c8482f45a987ce3a2a272c3e90b510cb645c8e810659049e1fc8127036d046e4b589c1016a42fc7b280ed0236277c5348a6b144629cc32c85f91199046e05a81d913da27944eb89e30cb223342ed89e10eca046c7e4415d82ba29a2128c4e504a1270623a9062937725ec8d046018c023f020d1c15f0f22068a4a5c94b100a0da42ea4389a08a0e224dcccb7203a0a1a2adc55b09b926d62e391a080ab06640ca80550a6126c63b88b24935f054c5d449ad8d8e43da4d3c62d1f4d2696334908a9343135426786cb1e29267e3658f1c933b15844c9898b0135264e02380430b25262e03680711039) (ReplayFast.packedGroup 6 0x2ee05d863d0c7e0c1429584192062279c0ea8a008a5700848188ad888330c14183841909e90c1683c80bb81760c14818852b004200ac4eb80610d6e05244f389e30ffe27b2295c30709ea418c20cc66d0b110b661f382d8860b02ec337900b0f8e1ccc4b5855504cb3e246fb40bb860e02ec27a826507e219b423a8fdd117a038c05685890d7210640db81fb2125099605d903104ca2a8c4f88a07232a2404446818793fe084c78740bb876602ec20781871cd10af62a18a28830f0c1c08681871e2211d4159903b209a40c4742889481ef0fbc3e040bb823e460405b900b206214ac1f88265060e02ec18282d10be102ee724862d0c5e047c8c0900b20620ecc1f8840d1e9602ec4e282cb07be17c41f782bd1046176c3399153163a242448288a70e6e03da15ec659145a0af207bcedd05923ec407b48238f1627f22f8caf90ada2bda295c3b307e20c1c818811f1c924604316852b081e043478889e11c7a22f47f49005017622544118faa8a57281c132c1c10cb6075c13285f1206214ac5368a69144617bc0ae88cc8be309940eb8a728abf3c2c8b6426583aa196c13289ed13ae40c44f383ef0b1e24044468f55165d0f461e88b2e84cb104473482cb04ca40c48058a9714562a0c2a3855e84cb0ecc4e2900b023e460487280b71f121ccc2b584111cd20b2c1d983f10cb617c452283ef0f5e23fc415826303e209941a3913907e208fc1f08fab1ff643643f18a390f16284a522c56d144d17c6805856b0cb61c4c5448a3114361c942a385f10ce90f468b78754849b0134557411585f60f4412681149477355c11d8c10947317bc50a42db85ba0b6c5074a178c8218f45734a118826086c3b142e98cae0ba2501c0ff1dfd26fe16f82db14451cf639e870492831c844864455a2c6457422a8c0a923b3a942e6491b892e374a488c0452289224603c8ffa905f3c044df44198cda10640e788bd1fba038c1529033105d1d1e6ad8dfd0e8e37ea27ac341021a13d22a4c547112113d6831891107e227b481889e70ada13d47128e7b0a92275a488d06303aa00845038e251cf615244f847f58f0a32c2389c5ef152d157e73691948a9302dc168c24105a2246c8ca426791ee23fc049882b05e241bc133452ba016418a01cc0d900710d061828a32865b151c51d4305860a0d0419644058c8246542a487f486830fc48059021142e28ea135c11f07660fc420582fb064e09ac7ff432d94860c140868a3703ae40548058b0315fe0cb45804305821a157a110c6410c7a2db20e3c7131239044613982710a3504361a0811104420434202834102222d9c1fa840f038e2d3c80f8b6920ce3f742958b6507c22dac3c29117060a1c8c14580028fff17744664405880a0d043ff82218cda107449783fb038e38f485190c104420e240db83e1207603740064823a09a40ea202c66d083a0d043ff810d1c7a3f740a1840507ea14ac1f08911060910165a88b7b080a2dda3b3c76706091a6e411869a868319b43ff810d13b6291c1a0857912812786207842c887b10f47e7903a8a5711d4336841d208214ac70f903a8fff04443ff49dd872a1e8a41dc9ed13ae10144f247ff8cda107423a8fdd2146112c1fc86a5221a226c0158168815b02b4095c6531f6e04ac0de43918722277235bc6570ffd057e20e90af134a1e440af883a84930924776410d821a28cc086866d083a076483689d8821b043452a8871149a46ac0a4810d0cb219b48338fdd218229140978e4f0f0a1adc52749dd8f0a416a4e0c5e5029104360868111138207648188e2513ca279c19689e2821b04440864951a17e3d92086c41f0802270432081d9206204344f3876d12a2338a4e0c1d913d925461d28f0292831cd474a48eb8a862a4244ad00b21922e2a448c7f5138121c60ec89da8f631dbc3d088e511ce224c7169120861738fc427910e86132e9c1188c3284af1ec4130410b84821c8c3d3830b0612095c085430b8f4e37241858870907b191441e4871a1aa098242ac51b1d8e118437e430f861e217a41ac49b182d20a61eb8fba82db004c007816c90172fec0c08c768fc7365c67c822b1a5d1d6e6cb8d2f0466307224dc8ad0936128460246ab80a211a2330c07b02c909160b7824489bf137c4a041178602045c43845c18752365a228c3ad05f60d0c37f90010dd61aaa1e2cf151999042e168810a853b0f0c3f142458bda2542045c48d0115090e1f082b7070908462a08754841f0f9c41441c59ea60e1207bc1a70b8206ba041c3af138900e616a87390a7e136c39086470f4e06c43308409102211444488895078a090c12288891c5a21544058835121a2f2447581c5053a00e4360875b01ee083c10880828a671e141ca8139215a39f429949d18a7e2f224e2c2fb21c5270e20b8ec3044a27443e1498f908a22fa49cc86510c70e747754123873a404a08ac115024600a218cc319095a27aa149c64705251a662ae8698907b15745da4777889217cc85b8e86842f15842ff86490cce22f479180e3042e07ac84085b88d6f22e473f884a85b30b641d284228a7722a481d43cd8cba2d6218cc9eb079a0c62272c9a31fb90f364ef89e31d3202dc4f683e90c8e1c8471a88ff111614ea18cc9eb0632277c4f683cd0c9a2adc39188c908ea41441fc8ac3098e0e740f7c76f03de3b644e443cd93da)) (q (ReplayFast.packedGroup 6 0x19045c788310f5a2404446815c82970c344f680ad14e602d40a4865703ae281c7ee90671c4a04bc5328963229a13d2056c0ad016a052c0ea83f3012219b42088fdd21460c1467441d5815a052c20881d5048e0b8c05a866f139a0b845c38d0b139640c4712903d1eae19545718615207e25ac2aa800715aa35547f3821283ab02b41f981d51c4a00844ed8a55204217ba056c2e90cda03dc05d81d5082219bc1fa80ad04f609ac2f88ae30c2a1554399872f1bc90ba60ea82e901760eea174c0f70176276a0eac14b082207543368fdd21460ba41f980b519d20244182c9370fed0ba60ea82e904d60082174c1d501ee3d5423a80d11fba04bc336841107ea02b413d826b02921adc50b8ae3060a156c2b141d585d205bc01081d51cf6281c71280b713e2176468542e982960cb41a080f70c3202d44b582e901ee02d40a4914d0f76179433a88c51c5a43f4503852914c90d0601589ed080a01842a18148865b3894186c0f713da03dc4eb85c313a909ae23a86530ff23f72124c24705c62482110c6410a85052e110866d029610442d58020844308840a5816f04920eea110c14b044219042fc8e19120222340c3c1d5030d08860a581d5140d052e0a58221021a19b42c980b50292195c712857900c2101457183050cea23144638e2d0fba43f4573877112322aca0a5c221021a0c1c2c983f30822419c7ee81430cda428c23a844b217e0f841c4890f029508862c980b50292088412489ed1c4a018432086570882276a110c593016a052432b90211c4a2e541358341065a08842ee86910cea2cdc4638771061909ae20885471c4a40841f9826b13fa15b4500426b816a40844e08e25172a05241f985ad0bde0ecc08f8e6904d62e2c1b8821f04ee09fc1298fab21b2183c390856d0fc62852307ca83142614cc52d45ad8cae16b47a184408a8f40847128b95016a052432b8a0713822a5c5448a1b0a66151c532867504d6231c52a8f31061917be527856d149516b670c876f078d166608384428b2703dc4ec80f71075162606c8a4c862f0c5c4a9416580da05922bdce25144506e67c381e103710726242819100ee07220e5c6b303950c160108ad9060a2b6a2b1cae10a6a2b9a2adc691119a2ae20a6c14d035115461db81ae8a931ecc2e945438cae1102294c65b0bca184c71f450987d2311227ac7850bca184c45f4115875e045226fc6470a9112e62f685ac8937104c637445187e21142221c6450d3110ee3228c8c82170f9408540ad87ea02b2212c5db0935048e1f28122883319142bd406180c20c62095c3f5025510164c6831884930c1c27a410382061d9a062c0c5049100860b7802087bf14243ac43d18ca214a21b8c3fb13090c5e1ef837086270f9421242d18972449215ec93b16a600a2132c797000503de07b902105a228ac2f782650cb60b441898a31057a1a42189c2d10176287a132c26513e20b4616880bb149e2a5c2e18a1485a30c5c20282d1017603dc189865b07a2182439185ef0ee61de41fa8e030e6619a43298e7b0376141c083855b0281101605d83130cb60c5c8598901111a17c459743d187ea05244e083d108321e2c0838fb72302194c05b85d914250f4631e90b30ada23f452588a10ca6205434c431781761de416880f714aa1c4c79883170c120f443998f891c050f461fa86530376041c2cc8a1a862f02ec3898a550626196c07b8149058e299419382cb062e3e24544854707a10c5e0a483f50ca606ec08388eb062d0c4e132840501761db48ca88fd107e23fc4158901111a0c4c3918e7113dd0c4e31e85ef062510161328a06862f18f432b858885a309940fa80bb0ef217bc07b82650cde10ec32d83171e620b442ac873314ea18fa168c3f50ca606ec08382d10cb6101450d443b87ea27d421d8a070c4a15b426e89fd020e3f8221dc405140d0c5e2028a5486270c5c583430b83e633fa168c7710742137c72a42c78ee20e341854213846e30420a2c3ff2195042e1ff88ee81ef099407b8a2303ae27c207bc0f70176042c52382650cde29ac53991950e4623fc4158145016e110c89a4145a32a150c32d8901111a393c5978a6c821703dc13289f881ef099405d81d707ce27d416e80f705d627cc2008241140e19048ca872305a223fc61480b71056042c72790eb173a0c4c1638b9e81ef09940eb8a07232a2404446864105ba084c4b480f70cea1cdc20d81451c42393c1ec82ef1ead05160eb879c822f051408b4439a2a2236a18bc659062d0bd620b838484cb0994810843884cb1074336843920fa09943368439017619bc21d8651024238f43c78e4f009a165c2c98563170241ca132c2f50872183c337855112d61ccc3e3826485eb0bd421c414b829643d23ddc65708822a220fbc1f710b919ce42e812f131d184e3f9884c887319cc8d581490cae19bc3098b9508722a5c4b584408ce710e405d8a4e887319bc30991ab017605243bc85dd0cde10e43b887330aaa25ac31fcf891be5184e7ee8143083a19b485191ab0ca6247c6fc84fb0c7239e4709907284432db41108440887302ec50f8a4d149610e452a45898cea1fec8da453d8ee216220aec15d0ce914ae2f2852a8a6b177429e84db0cea230c44788930a6a42147e845f18a8629322f3c93b0c2516261c6910e8a570e342f344198bba1eea182c5dd0d21) (ReplayFast.packedGroup 6 0x7bc74b822304ad09ae07b8e4f1d2e183409080bb0b3a247c7918dcb0f1e154c7d8843d009a117c2cb85f71df5095e5328a0714621e141ff8fdd0ce6218a111c40314ca28c471f884910c507be07b801f03de088c12b826b0176280452f893707fe432c515426b8c9a0e4414688b9020e23fc76d81bb105602dc1fd89351441095e326825708061dbc1ce8a5f1c7e408c4238a2b1c5a389487e8a8284af100c1ce8391051a390c08382dd03760fec5104223803e07bc53683ed0b1e23f43ee853d14ad07ce42b884683df29cc0f78a9701762994503853d07fe24dc4788939146107be54b82c714c9050e0f784c68283197c0d887a71079007e07b86c30282050c0f9801f13e20e743b784c705ba045e39189c91db20c4a00fc0f70282050c0f98e5308060e743b78a0905be007c46b8e4310c23e2451587dd0c1a31d408b41f381ee05040a18a3105ba199405d84130c9a0bbc0dc8a1b1c5207cc3828faf0dca24cc8c18cca828729cc51185c3141d050607b86650176104c326859d07f6091c0f48e991c4a3a5c497809103763b2400c801b0436041c2b4814109ce14b434f87071dba254c7ea820906ce01ac8a08a1b051a285207bc02114a603dc0a1902101760fd41358acf0446095c48f828684af008442c82570ef21ccc5af8cff03e62862143c02114c62a541638a0481ef09ac11180bb02860a1c48f80f6850f00841fa8acf20422d345b1873316be21643bc830a84d7008411180bb02860fd42069021048e389447c893719d21484171880d070e0f84178810301ee092442c83ed0e7e1ed429686390c761eb447e883f063607c41438f191226006c79290c681ef008481080f71735088e05d81432042186419382cb0445095e01083ed16662d842ef83c70b1d088e01083f5152a286451781f307d62a743b986450fe21c8c12b88fd11fe0f3c41f882b064231a41314143821a075405d876f028606ae010891f140a100c8658e25145d050e01087c7150e1c8454785550a7e2e5a085c693021502ee05d81ab02863b9c5194143835612b40d5859d0286088a129c6471dce19341fd8e97037620c45bc81071cb2228439088fd0f51088e0d58ee7017629544fa8a4707d2088c50f82cf05d61c8c1298e4f0ef23cc4076858918ad094e16789f5016e1df44138e3707922932111c1ab1dce02ec52a864d07f6389474b81bb14963cc452781070c8e1eb42ef8f1f088506ae0108a41035611d47ee822320162e2c45189508447008405d8a52835706ac05d8243043f00848188a94835702ec0d5821f048607541128fa90219087e0d580bb0106090a0d5c0210ad602ec2ce81d504460894086841111f209ac08f83b31cd22e2c10f837104ee030417e82ff1556094c0d5877500da1b248a08a1884d700845b88b0d0a662cf2112c0210722298a111c0210ad6105c52983fb023e0bec1d783450dae0df489c82230449090e0108a5284433ccc0e6812387aa414205dc59d0246050c01080bb148107de3f88a94817702ec0fb840105d107de05d81230042419c5388a630f0a09ac810838d0486229454a41439fba050c20e84750c9a199c834904b1c9e02c431c8e13121e15a205dca430176075409186c31fba299416b812f03ee042a0eac0211539048e182812303aa27cc200864d04420c348658a011d2e27c2091c3050cca075411081230c1a3a5c20f82cd08060fb43b7839d11ae108c7c4886107fa1f742f487a48247075420183050cca193411083ed024618444998f6f0a720c3451e8a8b067e2a0a091c4030ede0e741868a790bd21e943ee8a3d10c2048a186c39d083e0a34721810711960b32182c02103aa088458282e98042290416b839d219610c47218a2f0c8e2a5480c8a86822f393c7108121022e13ec0a781a900de20a20eac1d505d212b451b42e983aa12b40ea822107da0ba45368e971c9e0b3451180b7048220b426342e98c8a1934433828d11fe041c4158edb037602dc1fd82cd1446090447941d583aa0882146c55d0bbe137213dc5df088506ae81091810356069c06085e68487008443387f10c8e2e4a0eac0210ede29c48108a950fe2177c0ea88fc8443290c05d8a07024621843ee885d1c6e0b5c1108e9714620f245484221860e3cc454b85df1232286a0ebc021148107563ee8919143102ee05d8a72821b008453840f780422e241638b2a817700842568a9c816b01e42a740ad848e0fdc8478375050900ae391857a8043008405d80ad083a00ac0868b8708ea428407240ad804202ec1fb80ad016a07540a48e2501ee29cc5368a6912d613aa07bc65703ae27f45038a010bba137a010c02b0442008407b8871005602b4523402188ea03447ee812f0056043420e866d1c4a02d41fd89370042052435b827b080a2b0c5628535158d088601580ad148e075c4fa421394ca259c52d41d989b20f320eace2120c5061e1ec8eec82bb0b74515414b8cd21e44300406188361e4412189a48057018401580ad0cde10cc3c0907300c23864480888d005617e4320818680c300ac0ec80ad14e500ae056830d029619041f6815d07f638940159063029219b420e865704f62b8c3b787ad12022234030867482bb02b418680b5029605241fd8e21060e0fb40ae89c103ae3894110852b1e7a419c52f8a5b051a29720aece2507f6388405a81490cae))) (q (q (ReplayFast.packedGroup 6 0x130c023846a8043008418c42ff80422a9217ec02110b10ba60108ab085cb00845a142c78042298a15ec0210a950a4e0108a86851b00842fe428780422e12135c021152909960108ae484b700845024259804228ba12bc021168d094e0108a1884a30084547424d804227aa124c02115bd08960108a7c84470c5c76e41f79b1e32742d08d7e83e701ec03684d083df074c4fa41e38cca1a34494868a835f19347248096830f1e343a0415d8c0a198c5d9415192b20b120a2c6671ee63d6c49341238f0a177c42588af13b904861ea81e2823b0b2c12c825b04ba30ba089c64d201d02ae00f81491e2e048c7884097803e05248d580970156043c00f81490226193430385611c9e264c89e87da8227007c0a4810f0c0e193476280ab0cc6047404b803902260ff41db87050ef23cc40a2812102ba10842f98d92828b37fc6cd85f316f20e345c1412185de359208ec9a5153e26ba089c10f003e052432681f7012f02ac087801f0292181c331864d0d123b1401c8097099224cc25884bd0242403439987790db626bc1db842f065608443d982510f1102ee08e8b090eda2c3a055c01f0292043c30380ab0226198c326818703e61de476280391e6205441fe81ef01da041c20d814505ca3ebc7c580bb035e17cc11141af9bae306a05dca4701760e3452b41459e621de40a281af04472a5c5008a2b1ca6293a0d7c5f31bfd061e0a989a50f222f2a0a8c8ab0e663e246e38c270d62380a089c10f015600e488c801f0292198c4998f651db619343038ec502421de4399811304a605440ca8ea92342171c7c482648227043c05580392232007c0a4866312663d9476d86070c9a3b140908779022605440ca8ea9136a0842089c10f015600e400f81490cc624cc326905107ae181c07681ad02260eda08ec76f1361044e20d89a50f222662055c01f0292043c055866312661c1400f8149021e181c05591110226061c0a881ad076e007c0a4810f0c0e02ac8888113030e05440d68663126607cc3bc864d0072105c3c885d505de093475081c48157043c00f81490c9a3b142a9801f0292088c1298153076e007c0a4822304a6054c0a8810f0c0e198c3268ec5024200e40d7811d0a6202ac0da83d507b20bbc86382cd044902ae0d98edf015626ec20d824884a7043c326801f02923b142578607035a17543c883b6849b06e44a582cd1aca21ac0a04223821e088c00f81490c9a07da111c10f003e052430386630c9a3b1401c8121049908461088222849b1de43998f311f12382a090c1210ac233bc1e884a50b9d092616682eb044b1de43998f311f1235aa111cdff1b361e6470842119e7e38043cd8d9c83ef154c762414594ce291c53685f30ee237fa087c039003e05248d5810f028907ce0908f911c9e180c677824d03df44440d48f79018614c20c3c65309f600a40c381bc83d3054c4b741ab8a1a1c220a3c835084a22b424e8dba828b00840868a53145e281454e84030ede408a087c02114a60e745384039810623e400f8149203e0fec01c8247081a1864290897b101a0304298810f049219a42a4410f810623e4712801f0292407c8108607028900e604188f91c4a007c0a4901f0072193476281e9021e154a0a0c14116961dbc59d41418eda1dc459f410f803e05240a8801b0032043c23e8095065603b40a041138226051c0d440398042020c712801f0292407c543894f14822a745028a8f0072286207bc55501ed051630480210ef221640a241a182a2068403881bb0c5e11120b5c02114a62a7426e8a94828b119c2ac87051bda370c0fa848f093a377486e8c208283201403f41398042294c0fb8a9c81ef00845208a87140a3184547400d801a1d4a041c0830c9a007c0a481e9003600644978e251d8a03dc2a983b7065503de3c8810f0aa502ee5238a7314da10ec52b4083810624dc1fd809100422a3c54e8a53003e05248488a0514e219a420d87c7035615543df8a87208a445c29f8f251952070c631408380420fec7108a53148229c454a8a9d08020e7472182d31431007e00f8ee701ee408405d82e10106392431d8021153a28bc5318a9514321e142ef876d072a157a07bc01f1dce075409c808301ed04e600f8ee707f202ec1238a3f03aa03de0108a71044a087a00fc0f7095a007c09c8e25028205ac07b8e250cca24cc00f80f714aa287c5268a4905ba1c8c2f48541042211c446c88db1c5a220c2c787ab0946293c3b48447024218342cb4141803e291a09cc1410272007c523872f14aa292c50f8a4912ce0b747179122828303dc74b80bb1176007c0a08144827304e400f872f148e07cc0f78e4f016e29545268a4b0526259a0f9c0f70c2202ec361878f023a025c2a841ef803e050209cc0f70c22193405d859d1ede19341fd81bb1d32199404881390206381431c914b1db904e61fd8091083619940f4801b1d2e3a6412386110c9a04e476483610ad227ea0a0ca55149a27d45258a4f07d2136c0a0414596f6094c5ba413983d23a6449780c100360af200fc01f095a03da00fc01f01ee193433281ef0c1a3a5c7b7826b044607cc09c89f7028a27c209cc76f073a197c20182570f0a04e471f87b1108e17a471683fd1f123bf212bc76f073a408c51041f3844607bc07b864d0c1a3dbc135801f1d2e27e452b8a2303e638fa111c01f14e6) (ReplayFast.packedGroup 6 0x4c420381d5015e1e043c2814903121cdc33481b108221e9c084842d059600fc12c83ef2166090447b80931c6e0d4a01fc10905221044163815b049a0e5c0ea8eb5007d056e163801d04b6101c0d881d50f4e00dc1fc902101460ecc08f900b04d609640848b8b05ca0fbc8598241016e099a09cc037027209341d98162827304e43c082c7003a096c20381d5006e04c410f80af8bea02ba09cc411003a0b1c01b87bf0c5a19a4724814905fe059c3fa4109868a00de084803710be38b409c4037806e04341218097049a0e6c1f2815b2026075a0adc037021209ac0c183fb021a090c04b824d0736024417890ff03a904260c1823d006e025c8c540498e460c3a01bc15b02120524135801d04b6012412189a503aa04e439b88f71c6e05ac1268039064e0ec40f48259059600dc1058409053505ae1f683a321b50426121826b003e15742ef824d021205aa0adc15b05260944121865107ea075487e864711fe222c815894082b7090c712815a86eb39e404b41bf87f206fa1b8c5fb022d0b867a88036822f0b8408b436f898e1dbc47443698752436a112c5610afd045e08b8a6683eb0bb445d82ee822f045c0fa8225025629243b78a7e822f07d423a822506d21394722812b1582292453f8a25022e131a1b4c22506cf107c0d743618cc63aaa099c65f026617b41d187b0815f0e5c3b680af0f41020e773808285c300740fa420d8bea29b20d3c469230a119a0d0c41b0fad03de04c80a100e21332051c8f9003a389405183f30072007c08f8b8b07660b840a480c1017a14c40148909034e068403587b301ed028e01c80a3023e0ecc75183db06e1028e051803882370fc408d403f84aa094c106803e86931ecc4e1434583ae00dc7a540739fba01cc23a434181660f82004c3e90f4e0b3c00442a581620dda151c3af06310a7e14f82a305490cfe7528ea6867735843a28d62823b047461a4337866e2cd45a443378e461c8459841c588260712196cbbf03be0144719432b978205dc5dc43219ae235ec2498bf4861f1004120830f0b510c7640c808f0f850c6e37f88370e090c5e6cc8d970e8a362206ecfa101ba3ee437986fd0a390c565d88c51045a3132179cd25045a3392174c7110a390a961528c1680b301642928ff505390abe003871718210a9614f82a3092a302a151c4a1123509f613e837c853f30446f184991b990a7624b8316807718bc01d426d84da008a143ce6b1f2611aa011c3bd00460efa140c9971b09098e20b88f484c30f5484342579aee362c2778c3e842f14fc48242038c8a16120f8ca7703e212742478c0a83e3301424b8dac804b16f4747802483db18c47a341e185023b120eec5610cc6107410b8f7321463d6c075412d8ac2159c09641b78f8a3352095c3f9036a044c23a80151fb904661e783c310660a7a08ac72307de0ffc16e838f185103963b6864522e502be643829d11c900de0eb80af05c60964129812b006e075407284290232170c1d48243022a093208cc253072a0b1a072c0af04a604ac6fa83a1048502be171825904a60464171825903aa0fbc01b812b015e0d1c3b480e507e23ffc16382cb0f5623f447f87dd11ba1e7c3a787810f0a1cdc0db40af815e047c12641b783120522057c2e3015e0962072c2e301c9045608a8ffe82330464121412b85c604ac0c1c24302b7096408c825282570b8c12c838707660934057c1d507de04aa01bc2e3006e09641c381d507de02bc1d9824d0257436c10f403785c6039401b41198b860752072c2590e46075201bc0e50486094c1718337201a07840ee8d6d0eb6080c15180371b4a322418a8e16806f0b2c214803706de069c12640e583e20b8c20682cb04b2075439183ef206209ac32287af11fe20ac1318261016e08fc19d9180816b1a74866404983aa01241268039015f096412185c304a50126163824307160fb4179876f0092041c18e8aef107e191c47e8293098e389412c40498486257c69a826a803b234c00e81d5009209641f7812b0cd615e41358f37058e407c01082530726436a024c01d203e04ac010840f0cd607342bc8f3711a60fd40f681bd0c760b1c0ea826b04a60e4c172871c806f05ec2158c7303022fb200ec40f0292007c01b801d1fba411c85e401d806e103c1fa804919d2091c00e80c704ae14dc32a80e50169012602480370292007c23a8fdd00e60a9412b8168809300dc20783f513c2012400ec1bd003a18b4851404982b601240578119122902be057815b806e052400f8fb70692194c84940af8292007c02488811ed63f7201bcfdd08ea052400f815502b61f4c01088d310a200dc8c086551f6202ba0bdc80b0316060c5dd40af8c2a09140bd83ad05fa1de460d8181190500de0ad88510292007c0aa87d30042234c1fa8015050e00dc0db80af0d7100de1d68369055e18541228ec105fa1de4696859b19ee306c6df8c411bce01741168036836f091430a8f6b05fa1de402181b685cb07543908292850f056c0aa87d311a615520dbcc1b0316364a00ec1b7037a3afc00e4257881e0fd4347840f07ea18b440b8fb6821f0ba41c382570632043a12bc2e5050e0e5412b431985f6007c08f83f9206205247ff86d702a63f4c1c081a70c121f62057c0af20650c5e29282bc862725244c887491c110c3665d823117990c2e1f48c28860b)) (q (ReplayFast.packedGroup 6 0x115c1a9ccc1178a00cc1a988730fde016c04542a99d9a0db488485908493002c663859d046733447df859f191645c4661402f99922f14005859d0002330c376802f1f7e3e6c645402f99922f142ce802e834b33240108ccd0016130c26480070a4609240f680a51f8d00be0008cc3005e1594660402f80b2322c02d800119861bb40b7800b198e045c019802e81030164645805b0002330c2548cc100661bb40b7800b198e00be7678ccf005e3d8202cc0010916330a000c00b198e0004178402f90e61fbc04540018102002c66383c519820f24000802f0b42322c40c899f10d500be00083c900be05bc0d28819196608cc3738cbf0676016443f8c6d0fde00bc04541a58102002c0d681a900b30f14660800b198e01440ca8c8b0b420f3c66486cb09763dc2000c3c9078a33040b7800b198e016464585a1079e0fac02f800b0d1a0f44794800080b30f1466083eb02de002c66381a5032a32fc00080590f36333a0d2c007079231b40178cd30f660aa466640598792002c0408973078a33040d287e51e0a03bc02f805921ae16741e783d10d1901661a6837900b10f3e1e483c51982017c040816f079e32fc1ed83eb897633221edccd308de002c663810d0d960f4443d88b5051a1e6c2b58e85199d0f4619d86df1f990f3e66983c9078a330402f816f079e333c1e88ef905f90f460058cc70ad6117414688b11e0a0cec3738cc9200232ca1e7c00b198e1b54742856b051a22c4782833b0dbe33244208ccc8793017c0b7800b198e33442cf869510f621fc3cc8795116a1fbc65f8ccf051a15ac19cc08b0ef200bc19c8c6c878f002c2378081088e134c3758cc71e921bfc667856f1ec221bc45a83c6878b002c2378081088e134c0b78cc7078a21a44378f05116a1a5466886eb0dfe3b3c667856f078f0a343cd859d0b4232fc826836d19150f16005846f0102111c2698cc71ec2333c0b7818b8d92002c66386ff1e921aa4668859f0d2a21ec45a828d0ad61dd202cce4d1965002e664803500162f1201ac059000e1e1c66184c5058e330401a80d51ef23f246734059806e0164616878719860b9425f8cc109de062c78a86ff199a1b742918e510777225c15e418b8f0e330c1728059097e1b1c4d68ccb1f023e2202cc78719860b9401b8611097e33041dd8179031606046458cbf18da337c00a8cb318921b9c02c84e909da332c4cd86e4877700cc172805f011600843f387e909d23a0c44c8345057a1aec29183c48767003c23543af883e06bc01081d313f90eb66108ded05ca3772140c943050235f42d38d948503168414040f781ee051a1d1c6f309110e863328036873f1db4539419f871200dc0cf84c087370fdc81443958cc61a347c184b121050e4e32385088723198c3ab84ab007617421c7c649231d0e366e18dff054637721c5cd4b1a9e0a8c6ad4389835e00da16aca0f05aa28da1c3c3b1075e025a1c2cd231a9608a467042d385a6080a1bacd931af20a8c6c142bd891a0af2146c48d05190d8e246845286a712342274345891a3c1a19dc48d08f100062468000864f12347a24321891a11ca08bc49f022d021604281168637150408b43198be6045a189c49d022d0c3e2508116860b17ac08b42ff8bd2045a178c499022d0b9624b811685b3125408b42c78926045a151c491022d09f6247811682b73a940ad41e18c0e078202cc49700b1051620b827c825304a40a2429fa04e0dd214dc5c70df10a4e3658304830f19a40c3424f8162093a143c64d1db6010c720426f9c4a0082135cd7b1a761d246c0426786c616842cf8c9684b7153401b425999260d8c2d18d5284a7192c14491870a39094638a8638849b0c4c19d8990848b3d7414342438b8a172c28842418df601f43318e90847f0e9c3b2423d874e29a210fc00717ea08dc69e411f822e0e7c1df80a1023d082e08b870508a907ee31b82e70b8a0e1204fc0130036027a0f8cd991b121d246a041d78636051e0a384d7022d075608b8705028d06262a2811683072fbc1168d1082d713c483d4163996e035c27e90c282bf459408b415b8f06173415f413988e2045a098cc7903022ffa08fc3210e022fc424b8d6e821f24ac4b04087810e045a086c4d5053e045a084c257187213b461d40e589a207c408b40bd88aa045a01fc449022d00de01f8037054600fc01b824d021240c40af8245006e40c413580bd021e04340ea87df01c904268c580bd807e00dc1d683f903f60b2c818826b113608fc0ea83190c8a1db412680bd0bea0524084825922da1c8c85a88fd016e22842cc9180821300fc01b83ad063209341fc889b03f63894137825308a20b942e040bd806e00fc1d683f9113633543c889a50cd2433c4e1403f806e00fc10f40938b6218942d7403f83aa00fc08682c707fe19141c8876d1172052447e88ff120619a4450888b10ca042405e8093049902f601b80bd023e39248058b8b0c5e0a4c05b8777022e18242f182530caa0b6412c4109807e04340ea88b911fe222c1638391029219a401b8093049a02f408f8e4920162e2c3178293016e1c9c12c86550bc6182408b84f704a1024e01f810d03aa043c1f4816f190e1f7c8c5403f83aa0b1c01b813902b609341cb803f085640c413586450eda17d486d870307de1c64172903704b100fe01b821f003a096c163815b049a) (ReplayFast.packedGroup 6 0x107c01b83ff14b61b0c010823d05ba00dc8c18143151104768658a8881d70aa401b80eb0552288c0648149006e04740e981dd13e1047601b81d313e204ac79b89e881d706bc4eb40c981920aa451140c9806e107c06480eb13e1032601b80c90256287a075c1af03a6275a064c3e5019228c2071c2a9071103261548a23073a00dc3b781af0cca275c2f681d30bc227c45158fdd083a04bc0e790a3019228840aa87a511ce23c471688651c6a404c5138a1d09f6038c2dc40c987fe1e144e3884f06ad00e67738038818704e46e9403f807e42c2055c25704a1025e6e283c7184900be01780368107099c12c402f81060074017900b012d00be0418653005e06ec46081b5018626a2017c08307fa38943338653003a0f541ec8f7507f2428c0e681b9005e032427d840503662004886815716e614140fa83b509d2056c07290550582043c3828f1521f2251c35d80ab03163cc409840ab9a7a340c0c78d3918622f82017c66707aa07341fc8f7501063894329801d1ef203e4094802f0a9a07d405580110e6a038c05883db054a0b3486180b51dc60722055c3f9003a0efc04186530cce38941fe83d5039a0fe47bc80f9025200bc2a690a30b720f647ba80eb067e05a400e81b9015604720b4c4ff016a0a2c31c8ee319e202f208ec01d01060ff41ea8f7507f2199c0e6802f0a9a0c743828d41214e0e62055c18b080e047451182df141100be1fc80831ef20f5433381cd01f204a48518f7507b20ff47128653003a3d640b481f91e6e00ba041c01d02f600dc041864d015505ee01b812b02f507d600e81f4849f0b5c505417b87e600dc32681b90cce008400e83fd044211d420e82ef0e660efc11f9051063a05ec0d9811d049e0b3419b424f8c9a11d482883d700e6107411086670042038c127863903d60a6c1be89e882f71ccc7c4817a84fb09f4189440788421d92110c64d0cce0882202c64d0cce032427d8501100203e40ab86a316250e2e1df83c8854b06d41ea86670c9a2e8c76d8927054a39020e4c1c9071504a67608583025105a628d851909c21ad46fc80e505de2472017c1690bfe3e4c2df8f31005d0ff61fe806d104a238476d43fd8cce3ccc0e6806b07aa427a19bc18f066e350a1f9c9b3006d0fc616f82d4842b08541f6c515064d0fae1ea85d687b702c4054851e86330c645004313862636da1e8c2e70d2d0c4e6e782c7182509f6189827d05ca301a189cdaf062630321e7c6ab0b1a0c8634e832100323a9a1e4cd891aea0c4c5fc43c7858e377a1e2cc1905ca37521bcd15110c10db66478bc1045a3242017c02f1ba230541638db886a737a41898c1c86833a3c34b87c2867730746fd82f11bb50ce660e8dc1022e37ea12bc3410c7105ae189830f1b7900be0178db105ca3022017c313005d042612b816b02110c8634f846109cd0c7e17f87a2857b04e41828092855312b401b42658e96383a124c247082621d430d423389fa16320ebc4b5096645020d2c3d51e4d066618d89e4832b148c2928c5a81eb03d4876418b9192277a0bbcc6b22a90296382810c8117319462f82a318b9016e3828c64803f007c0a4402f981e09f460a40078aa60392000c00b198e01645e28001061e0bc408b8cc9000e330c66086ed1f1500060178059178a002c663818d000100be02c8bc500b601746458cb3005e32fc66f8cc8805f01645e2805d1966017c66186fb00b6322c0058cc70f361e646678ed119a1000602c8bc50016331c66480a519a21e643ca8cbf199e00040178cc10952115c661869510fe1fbc19c402f9992002c66380a519a21e5466786c900b2111c0eb800b198e02946688795199e332402c8bc5095e062c66140018042332402c8bc50002330c2548cc1032a322c019800b198e02946688795199e1e6465f802f01161fac45a828d02ee15ac3ea8c6c832b01645e280330016331c0528cd10f3232fc017819518da15c41468ed7011502960528cc9133e330c02c8bc5078e3302052ccc9005e01645e2800b198e12a466080a5199e3d842b7886f116a0a32052cf491991016602c80a509863322052c059014a12dc66440a5998200bc052800700b2002c6638cc3099a06640d28ccd0a460c8443b8e830466333c3ca844d1fca3342119ccc30016016405284cd033200bc00381a5199a148c190887911321b243a28ecf19961a9c39684e905790696661800b00b202942668199198200bc0038cc71fce332c0d28ccf0f361e542268cbf19a221a42e48f05196601a419d41a5814a002c02c8841099906660058cc70dc61b7c3738cd1199a32cc2e48cbf0f36210466741778ae205dc14640598016331c02c8cc305b2001c052cfb31991020633190c280b30c7c3768cc8805f33240058cc70bda0bfc02c802f096e330c2cf8cd1003e334c3d981a480b3002c66382ff014a092402c8c8b0b42330c25b808117890166375800b198e01645e28199197e1e6c7678cce814b002c663859d0466002c66382ff0bda008427485df014a322c2d08cc3096e12a41a940a58016331c17f85ed00421534325859d014a333c3cd8cbf06da3d640b340a58dd615343ae86c9030a13847d680a5208500be664800b198e17b417f85df0b3a00bc132802108ae193c12486eb06f2322c1548cbf0f363d246674379805e002c66385ed004213a417f85df04ca)))) (q (q (q (ReplayFast.packedGroup 6 0x99c2b0898b1326447c07a809c803308ec0e7801904ce262c3ab4019808e006436c82a104890066149839519ca0e54223819f02aa0a4c11d8395008e054c051801920ee027429881cb18be01bc65381c3069e34920a9c399052608ec0e78395033e025425e831306ee00ec236819302a6229c1a38ddd18f60c4469243998526073c1ca8dd286230c441158572872b011c03884ab01390e463e6881b043109a611d863104d21ecc0d040198022006404e438f9a1e08b45f642299e6a15d20b4c169046e08a45ee41d5899e07521bac1c906ea0044338438d824e1d421c3c11d0a7e29aa054c23b015108962b0911e815307241124037815200da1b3c367006d088611080368703233c01b437f9dc200da1bdc395006d0dde1c8803686eb0e3c01b4081810200da1b9cd4d006d0906120803682bb057401b4287850e00da129c253006d0d86421803686af26f401b41a7834e00da1a4c92d006d0cb61968036867f0d8401b4025804a00da0eec1dd006d0cde3f08036836f06dc01b43278c4600da122c245006d00ee01d803683db07b401b431d902600da095c12b006d044e089803683c7078c01b4317926600da189cbb3006d0c067c9803685fb203c01b42e999b600da170ce5f006d0b6e5aa803683bf077c01b42a59c6600da150d187006d0a7e7e2803685173b9c01b4125824a00da0dac1b5006d076e0ed8036850b11dc01b42819ede00da137cedb006d099e735803684cb3e3401b42599f0200da12bc77f006d09467c18036849310d401b423d9d1200da11dc663006d088e33c803683f319dc01b41f58bfe00da0f4c60d006d07863058036839f181c01b41cd8c0a00da0e4c649006d0706333803683771f1401b41b98d1a00da0d9c68b006d06be344803683571a1c01b41a18d0a00da0b9c683006d058633f8036827f19f401b41318cf600da096c64d006d049e3258036823f16d41df81f08207359c1328df081ff068401b40f9806e1bd4325817305d20612058c5230dbe02c2063cbe517a601f603486e7043100e601b864b0dd23fb470d8742801b00dc28d9189101d001e01b864d07f606ec01b803907f6091c0038413102e049a003c039000e3fec354800c8073389401b803901f2256c1548007043605841da807900fa006c06383fb1176008408187bd0c1603fc08f4103829206ac14040c7806e0fec32681bb006e001c01c813f001e01f403c895b025a17fc8cf4007806e00e413780370072001c15483b902c2013c06383fb1176199404881310206059c88b8fef1d3906b6550803683573814048404f806e013c01c8e250042001c15488bb035603fe01b816702920ee40b0868301fe328a0d5c0370072001c15483b902c2013c34185ff0ef23cc46d3404f806e00e400382a90772058445d804f0c0a182c0a4877902ce3cc45018c9e809f00dc01c800705520ee40b0804f018e0fec1238e2513721c141e4404f806e00e402787050c1603e44ad813f806e0fec123864d083606f440b8654809f00dc1548039000e05841da80c707f61934027860b22b60f22027c037055200e40038161076a031c1fd8247027e09e413b8f6712b61f440278029062e0ac440b413f8ef245040a08d9a818f00dc01c83fb0c9a031c050860b12ae06ea063c037000e00e41fd80c7027e427c0358071006e00e41548007076a00dc154814900720fec68486650122088c0b087b3050104fe01b8007018e00e4326866301f2010c09685d10ba60f747c983d281f300dc1fd8aa0818f00dc01c83fb11761934789909c800f00dc1fd864d000e06ea060c189023902f626980bc80ff3a6401b401783ee08ac6484007806e001c0638e98800f38940034015929a00da003c0370072008415483bf07f622ec32681bd0182005c13f827700fe25fc07c8f6b02b200543308007027e0dcc3a94007806e182c2c38705000d04fe01b824708260b242b583fb0c9a06f406082a90072008411f83bf1ede33b409f867b0b1a06ac5e38bd517e630045fb89b717e106ae0c6811d130236443908a1a827f04fc01b407f806e0aa411f8039077e104c1fd864d07020dec1808249130e06ac4a9807f01421ecc3dc8f8280ff00dc098807f0c1616f20d5c03707f619340de82a9047e00e41df89cf056601dc0d581310c161a0c2c3811e826304c45de41ab884e00da00bc03707f619340de80c1048e104c01c82c1057e005c454838104921ecc3dc83770d11063e3da8348831706ac000818b031d06ae498823b1289062e115823917a505ee21f82a1214d05a65e782311979056e29185251a8a023c62941579a0a08b45f14143939e0a1207ac19301e904c60c6904881630eec19340a9816202a4744412997d6355c1878d5a81770b6c07540a38176155c05140bb99aa028c09481530d86198c30386810262067c4c4881d233e0dfc2b3829f0356154c38284fb2036050c1c680bb0f360a5a0a1c375193a31640e180ba8263181c0a983870359028e66a81310c0e056c0ab87c701460b840a1415b87621f1a0abc1310c0e1c14301812903d23a841bf82fd075905566bf82931add050e205819f085904c64d781531d421e441c083b103c21f1a094d0d306fe1de208ec11d006e0aa41d78a68823b047400e8a68823b00dc09489fd1fba04ac23a89a3149604745134129806e07041d7411d823a) (ReplayFast.packedGroup 6 0x3a841ca869d0db20d2c43582c305520fc203ccea1072a01e436c81c280f3238c007801b1d1e08ec2358079218507a6368870c83cb0094070861683b7349c1188c10839f455c6ad41c390d624fc18641a7834e45ac000823917d5069e66c8bf9046e35020ced13f06da168c6118d31045a33ea0cdc2ed0836004a0cbc12702a505de1d081b282db049c092416b824e06aa0b3c12706e50586357910a82ab1a8486f4153874206ba0a7c3370c2d0536093833682830e84189409d83ea027207ac14701ea043203bc70500ed04fe26583128237345469d823117e503f63238643152d03ce187828d0b462f02074c9a7035503560e7814c803b007406a8020803b03a400e8539018203a40e08257023a14fc5458a91070e259c47e812d11420c040a4812b08322932074c11d0a7e035401089ff0552074c53540d58a720d2400f40cf90d624fc5e682e505e503265c6872316b502fe2b483aa813f103c0b3407783ea051c05e8561039208ec31c84e30a02027c03b897103b607d40a3825b017a3a841428e25036a0f541ec87b30592029e17582cd022d027e0fa81eb0449021605d811680f313842718185090200a203ac5751cee07fa032c07501d101365fc8d7f05ca3622013c0250c2d004e177898305d9003600683a1082e004c2df835107461f0a009c00d0742019401280130b6e02240ac838d08cd004e006841707420194429802501ae185c0a4819d032e053c0098bdb0b2a1b543bc8775004e046c7ff84370ebe0fdc7328511017600b400580c904be30da009c3471e620eb2006c06510a600342df80bf001a073c026802502c23dec00681cf005e3e7a006c04d00ca0034293826e801b009430b804d00ca214c01280d7033a065c1a3801308ce0bdc235800d0d3a02140534013804a019406b8197033a0d1c03c801310a6003c0b6809f0a060a6405391411b46431482c82ab0499029e0a083ac813f1194826853b08e901e60328025024e0584233846502da1a8434e879280270134032802500f2004c882890a80f338e40b681c10fd9004e0ce802500ca035c0cb834700f2214c00986a119e20e8431c4013828211ac009800f02da070431c913b075901e6429802501ae450403c8ffb0d521a74678846b0c7207040b6404d80ca0094026408591224502026c04d08d61a84678870907420eaa032c0650336009404f80850705019635e80e4804b01940f481e10142029c06781f503c203540dd802481ab0784053806503d2028481883bf0b6a054c0b98d9e819f025c072406583c203540b9858703d2028438280cf00420304608870500c9033e06a82230afa161c1c68463019d03560aa81f92226035206dd031077d03560f08552817f37c46ef82e51849029e0f08704810b01041434065830231fa02ec45904b100b602e8065005a09f4042915501130134028826e810b022402e808505ca0bc46f281f5029204e4016827d00ca035464081e903022792044c08500ca00b402e827d1b9e0c3c1e280d503d231f40c08198810b00b402e827d00ca303460982d9078a03540428c2b044609bc0268176810b01740608c1280cb01740168c1d1bd20b946ed405d805a1c1419d81c30aa600f601e850d1ef100f609f81f9017e01442c3850d09fa0b4431c86a1007a03f40e78568807b014407e8e40805b000c2238705067200b40b98e0e805b1c141a9800382d60b1c75081a704ce34bc0f2805d005a08c404289230eb6358406b80db22be45f41528c851886120c0c88b7d1d1e1a5c36e8cad18ce00f4001835501e6029c1c8402d9d4234bc14782990d7a16f4656800306aa019440d881f1d663e5c044859d047616cc0fa887d0756035c6428c4319f21b8401686bb0d3a07f4753830712b5022614785bd00063a8469786bd195a01944108fb50526161c0448c84851f3a8469781271bf60c3c6f484fd0546000c14781910292168c656428f8b3a08ec31c85c5195a0d54032881f1f2e21f43ca8c850a4e382a133c1a702d6453c756800f22aa020427e8266834f1c146e0416b858e069c6e0914f0d7e154c6db828f02d5069e5e1823b053e069c008800f1d4e245c34e84650b020cb2147c1cf051e0082163cc070ed63072151c12709fa0f4214fc3cf19d50a4e242829309050a660e781e9053e1214149c69d0765064e09f81f909fa064c31c85b3090a120c00d9128851f32940bc8c06819f07244658fc90756033a146c30f18450916093828083c70efc3b183bc83970c3c195416f82de356a0c9c1c90325070e60e8dc1058e376a04bc173012d06e611d81c91d79064e0fc8f2c82df353c1788bea82ab07a40f082e903c5054e2da838a8087010c6bf41179a96356c08b8bea81eb03d45e185610476072431c832108d21aac007837481eb339c232877b08ce1a74801810c813b08ec0e4899c812b0b5c4f9408b84760c5c00cc01903760e22021cd8f054635d200cc1cf003206e201ecd2f18ce0a647044019863a049c2a94005803200141a44019803203d40cf81cf00da406c03880951e2e1c140458ca71ba6070c18c4005800a010c020826e800b00640cf81cf0b3a05bc04e84b10992054c0c98d7f1b5a374c63d8571007a0a344598e831d720d8c362815519ca0a3c183800482ab36b43608ddc82a7073c04e837b096217543d98249071103d611d81cf0392)) (q (ReplayFast.packedGroup 6 0xb0c0f9804b038a1ecc128404b877a043c0a48a03193900de038800301c60114148806500de01f44e7806b006e012c07380ad087e0ef41a684e9017601641c2857510d203bc03c8d4e80fb038c001804500c201c4266806500de00940d2807d077a0bec041809912221b3c3ba408381c601840388003008a019403e83bd058601bc09381f314221ecc3dc825080fb0194161800301c6011421f86d30d5901be1df817a80cb01c400180e300c20114266802500ca01f41df85b5083601bc1ec82c51e9a0d6c39580bb1e62351a037c0e300de427a03ecf01120d0196071806100de23841b08635120e00442cd80e700060114032808f056a01f404183bd043a089a041c34721121c3a03ec0e3023d01e603e8d0c80e3038c050404580c20154022406184b6028202ac4c30141011602280550d5a0184161808d0dde104c0a84061939e0d8431a813f0e090156363851b139e238403782c30e0a01b43638517134e132c1ab82690f6605240dd80bb01050116022824700aa1b1c713896d07d6401a02ac0450d5a092c57582470e0e0b0c1ea8142808b01143668055030a1ba437788df0585014e1d08fd4809700dc715401783ee012c00b822b1a561684692404b99ea3c6c6724005851226fa001c00304b600142538244800b000c00280530096096c11e863500c207b437d825b024e038c25a81d700f20ef41df81c300cf0bbc43a82ec80c3000c002823d0c6a0964029804b04b6049c394806700c212d40eb807100f303540e1406782ba1e0a030c25b03da08f2029c6ed09521b9412c400585520184029804b00060bbc0028067039a1e0c0e1406780060184025805305520014033807185de070a002c2ef04b611bc25584b5008203dc0cf80050f0610fa030c0030dda018437f406784820c4a030c4b30952096c363806680a7000c02980610dda1ca4259825b00cd0186029804b0006096c237806100e212d4470819f000a1e0c21f827f00cf269c189406180a6012c001825b024e051c0e6878300c2269c8a080e303860354136406184fe070a025c04b00a7000c25381408097000c030805300ce1a7423d847f009604f437b825b00aa038c03c90d08103098c1de4079850608f4271863705c20efc1de8201214a0d947ca8028809704f412d82590a2e25d402584e30412081c0718029064a2c9c0828365013e0ef2033c00304b601540308053024e06143698259134e019c0d580e3039a173403c8783010204442a7888481031b4c12c825b00ce020203cc00304b601840298055030a1b4c12c806700f202068838335035901e612d86d300aa009c3a1824c80ab049c02a406184b6049c37684a90d9a061402ac4e11c360a0c1b0405380a601c407180e680a7014c001825b028e3db422c845b214e404457682fc80a7014c00184b5094e07343c190a7004e0bba029c0030077096c0b6402784f209dc12c40038006049c040837280071c1401380031d42450c853812705de09dc13a81bc8007009c8a187050006014c34b8e8f002603fc01d4053871208ec1de83bf00a617141c68f0102b1014e01383bf065e0c941de91430e0a000c02980610075014e1df8325077a3a842de82f4804f1c14750846f004e015407185bd0d7a021403c88ed077a078c029841501da0c540be8087179a24fc176886a810b0154040c5bd05c10156382802708de01e4154805480f30014050405580061c14013823b1d42049c8a081470076020403c807b0b8a0e3431c850100aa06fc1df4081828e049c37b82e709c213fc0c286db0f220edc19483330836024446a808480f3014c1db828b0779014e051841303c500ee17683f1022d009e7508ef10d2e064403c801381c6009a006c0190141000e3b583951d42049c001800d0de63a3c0f4823b0026014c8a0803b0102035621581b28103049c750914101ba0bbc15380e3004500ee7728e8f0476049c31c80e10075014e36c80d720222152009ce8f0476058c28688e300f63a3c11d83951d42049c8a08193054603cc06f902907ee20a41db400d80060e54750800d00a6064c0098697032201e60ce814880273a841ca81932282143428584fd024e08ec079826101be004c81483d722c21a74040863908d607ec8a0805100f2446406a83b481e70bbc06fc42b035d01e61fb82a92051014e00186d900a6081c12581850dee0aa407f82ec801b000c03c800d0db2035c808802505f900367508395024e450406f842b01e6038c00685bd077a07944148505036903ce1ca8ea1055e44fc0908127047606aa06fcea1024e04ec06f81910d7a03ca09dc6970b7a03ce11d81a081bf0abc09380f3227e0cfc06f40f381c600940a74079824e140c03c80e303c901e61ca8ea11fbe0abc89f80f300f21a5c06f4079872a03cc2898503024e0b9c03c40f38486064203cc31b024e03cc0a4823b06921cec0e589e480070e5475080030a16140c368807900a6081c06b8729004a020437b81cf025206440a480f303b501e675083950385000e03c80030499048634b819101bf03cc0a4400383d60e5475090a701be000c1508053040e0a548af813b004a04847c782a50c662df40c88149175607443a38305035205f2001c1eb01be13f41ca844700063a84093886b05120c2412e81f910b60b0c11d90c30c7211ac2e29199223107e68d98a1c83d7) (ReplayFast.packedGroup 6 0x38c1d089a10dfe00043538080800b002c00a80170006009c38280bd0a16143400282a100520bb4177839b000d00a60028027002e002c0018705017a13f4286850b002a05bc12989be800b009c00b800b00061c1405e84fd0a1a142c00a81270052118c81c816f0ec20012014c2ed05de40b40034027802e002c00180a4802b059c005c0170006002c00a80e504b6025a00ac01504b600f200ac16d004e0054071800102260efa013c0e3002a00041de83bf002e002c0148459027a0cc40e1835d1012071c01140158016009400b80e30006035c00a81a7004e00cc0dd814d002500ce009802500660efc4d280890d4a11ac10d8fa0802b004c11d802501ae002c00b80e30006049c01a914101aa005201ac0130476049c01a81bb036500d6009803305da0ab44d24033821e0ef40264027819e25f2011c3a12291002e382825b1fd6009c01480e300020ef41df8023002e105c02986c70a2e138c01a897d006e00e4020800b071e1d140194035882e0e841b587c300720adc10d882e804f00ec38240238d9a3fac38286ff004645e401380b50e79008e36686ff0dd61c144038feb004600d4170803707e1008e38c86cd1fd61c1437f82590dd602e413882e101c6008c0004035806a005c00184e9009601146a8802d1ac2017c12d86cd1e2a35640588d688097005c853870505520002022c2830da604f402287fd0409011601280e304e601147f38249004501163948273002e038c00184e9008a3cec6a782a101ae355c0588d630de20b840114035804a005c01a80d7097e2faa01ac003002e2f9401a804581ca096c0af403597a601a42748705006a096c5f780b117cd00d67f38f1517da343c366822d006901063a58168806f096c014801701c600041df83bd08260bec725800301ca00dc28d80b912fa0a440ea8307069a13a405d800b02ae15d403a886910da03bc44c80c7045a341c687829d0e8a1c8c4aa8d1105723b54638818113d900de0718001077a104c00b825b0006039436380528067060c005402981c6000400ac3bd00ce0efa000c01704b600cc00082ed05de00540148037024e3fac1404037a28221d487940298066000417682ef002a005c001825b03aa21d4027401588260ab4155821d0436092c0628729030a0174065893d00510006022803304b6005c0018015000200dc10e821b0096201c372873100ae0102000c25b002e000c27480550dea086c0258055011e26847f38807097e1cc40008057846e3e62000c001175a08e469e8d3b1a7208a414e404b81ca1c2c0d34041900e1b9439880010472439c69e40378826429c0c5849b05821b343758958802b0114019825b002e038c00184e9002a012c853818b0d9a1bfc353803705f6051201bc9650b6a046c02f80b1006e0102025c0150066000c12d80e309d2012c8008ed300ae01642da83f1008334ec0208d3c80b30bec1fc83428097005402280170006096c27483f11a9e017c0f88a3b0162358a00ac0170006005412d89a100aa3e841d081cd1cba3c5407c801b017e0392022c033002e000c12d80e3008a16d402580591342073403180550dea01947d08ff11e2a063c081406584b6038c00b8003006601142da804b00b226840e6806300aa0bec20982b707f20f82031c2fb05da0bbc15682b1054e0fdc1be86f101a501662da806700b2018c4b28a3b17ce201c15d40638a461d245f2405997de08d41178bd1183e201c5ef404b87520e94569404580660d3400b800304b62fd40228bfd00961d245f0404597e62fd40228be117f23f9c3a58bfa80ab429c3e7818a808b0bb415982ad052201145d78bd50a4a1b9c1f6821880970bb412d8bf517fa1d145fc8bfb0d8e3c7407f404580d2018c5ea82ab175d00ce0198e2505dd00de5fe82370462366466e88071a3d00ce071810f04b6005c0018037006602ec16f8a6b14ae012c022826a809729ac00b8003002a29b407189df04b626840e681490cba04d4091404583e201144b28807043d01160ca9055236100ce12d8017000613a45f08d3b1a7a017c019804181623512019c25b1a7a000c69d801717c213a44d081cd1a8212fc3568d390d761b348268033068a062c6a4886902b61b8c7828e50806f038c087825b002e000c1f88be11a7634f401b8d451f422aa478a90a6806f017c27480b0802f00bc0718061048a038c030812702ee005c0228037004a038c87785690082012c030824d044643bc0128127050e141c31c404b806e038c87781650082005c03081271f4233cc09287b700b210fc7128174808b06ec17640418e0a132c0224037806e073403840378476038c030816a802f038c030812701420c0401780e32176038c00b806102d9005e01b8017019a0bba00bc01701c600948778286802f038c01b8061002e0154020804b0a360bbc3948fe70dde066a025c1270f9603a2020c0e300aa00dc050806105c610340f6823d0a2e01043638fe7120e0fd44a980b512b9005e00180370096038c877816500c202842668979120e11640a480171c8e404417e40598f66078a025c0e3006e0184093804b07420352025c0e3006e0efc1de82fb0826227a022c0e300c2091201bc037008e038c050890711be116435682c2806f038c0308127024a01c400180e300c2011426681cd024e00dc4d3851b0082273c4709059120e))) (q (q (ReplayFast.packedGroup 6 0xfa4109890310ca404c51a88ff1116047432387210ac2072452e89d1088e06e420d804503be03ec055833d02c2074c41c847513ed00260008367001200740258561039200841d3811d134a1e440dc814b082e068c39b852d0e2222a416d84e70e860044059800b0026005c6f783dd0029005e000811d0b1604dc0844015831a2fe2009cd871b2230f425284f31ae5002e1d08001003a0d9c010811d157e0d7c15f80ab05960f8c48280128013000404e8705006900161ff800106ce0084004800300160b7c0e989ef00020d9c0108009023a03f400181150009000e0018a96801300240a481dd002e0054075401787fe00041b3802105ba002c009401580020ffc1b38021002a002c16b81d313e640c4003401580020d9c010801383a6281a006c3f303dd00261ff800106ce00843c2813500120b5c085800b0006003454b400b80020d9c01083a707260472004c00900020d9c01087850bda0ffc1d3800b06f2108a005c00106ce00843c285ed07fe0e9c1e1800b090d00368188a5480131e140008367004217b41d380090c4e18a400684b880070d9c001400980020d9c010801505ba03ac09a87850bda0e9c08e80090e921e8c47288e711262224009401585be00041b38021026a1e142f683ff074e047438f871b0f4623944228893090e0d6404981e705f21b9c34d8030801300041b38021026a1e142f683a700120d64005c8450015004e00784f90c3a187a007c0b700fd002616f800106ce008409a87850bda0e9c0048093001b224c005c8e50f45000e2b58002801300041b380210f0a17b41d3800908721d32004c001023a062429f80288007000401081d3140e000c002c3f301d5000e0008021074e107c08e825505ba1c941108733025611d43bc8f311ad6368487d911b00460ee2000c3a1002a000420f80091c4a000c0068017009a002c002400d8742049c0068009035500361d080030a1a08cc13740058e0a0e8405e80a708360d02001c00106ce003471280eb00121c1400280bd021a142c016872300050016002800d1c4a03ac0018723005a0bdc05a90028007003400480030e0a27b41b88c1702f232aa002c00d1c4a0014075800900061c14000841f028e029c0c38ea70696006c0078f4f0072143c01687230026281a006c00d000b0004015800480173bc40134005874238940048001083e1c14005834108360a4c05340038e0a0e84004800303220014093810d017a13f431c81010ad21a84044846a800b000c0c88009000a0a6c01383a1024e18e427e81aa800b01b4001819100121c140029191008e007c04d4003874238940048001083e03ac16e802f00760064036809b2136011c01e89950e0a389400480031d96084201ec0010012107c3828791021e000c021403b8002107c0048e2501d60b74017800b8002002420f8705021a02f41b3800a805f0e84093848b00f61afc2e28ea711c6061c4d2903b05d600bc094863909fa045a017c01921c100ae20f83890141007e0cf8210802f022c00f40158626002601780011c4a03ac16e80e3002a00244e98a0713e60e9c3918401041e16ec02080b7140240e44fa4009802a038c000841f1c4a03ac16e81b103a627944f689d902fa012439c8009021e00f200ac0e30002107c71280eb05ba106c00b840303a627944f6801513ce16ec1018f02802f106c07180011c4a03ac1f389d313fe281c00a8a0106d227ba00ac1f500760522009c1d313d900060158013000226945398a6b009e028c382831b13be0dc400a8de303ea29b4712839f01d637b439188fb1bd10056027802b0026000405189df06e233540b980f1002a11bc00b404f82ba000201dc3a103c21c141a08139063600148898dcc800300ac0098a0f14e60004071802513be29b41b483ef0af500061d0802b0026283c0008a730f4e29ac0aa86a90292049c01d825b1592111c22b8a6d0bbe15741cf8645174237fc2bb8ef303b2227201dc2ff0906030a009c1b7024e0dcc092825b002500ae1548a730056052452b87850712277c1cb8135007629b453583a104ca0af4457831e80770e5c01d402b82ba0e244ef8371021e00ac027846f12ee0052015c37103ea29b41cf8a730c8a00ac381404f8712005e1d0812703561c140058016802b27e400a8187009e1c140978dd306960a5a00aca6b01da005402d404f830e1c146e98bb71955013604e80768093107c07189ed13ae27642008049059a432c4ed89d913ca066439c8621064e05f2024c3a1009a0c5c1d0825b083e0b3409384e913da27644eb89e708021c8c32288d1061623f447f88a110560c0418990750292176c2ae862b009209ec3e48e770ae901361d08264809707d4054404988020b4a022c1f504490106167804880131004004403d8796046201dc0af0782321a00ac9f901b228da005c03b002a08ec098800a8077070400a4039825a390201bc3f1049e0b5201ac55301e900ce39b84db0a5d00a637380690429009e3828004802f005c1d0812d0aa606aa00bc2a9025a0e241d081ab00c2082a00ac50d036a09bc1fc823307bd002e0098149000a00544d58017004e002c2334027808e01441818170802f065c0104015802607240a9400b860a38946ec8e07027203240e989fe800b004c03880bc8007067c0504001802e002c001800504b604340ea86cb002a) (ReplayFast.packedGroup 4 0x191c390888711ee24340078a50800f000c4fc81b100020e240108a6b000a052432e811d14e6191c3d384db111e21141e688b714da40c45238e3f0266295c3c085a50066008a002c001023a000c53986470e4229ac1c48021000e29b4106839f0f5223f447f88a11116001448681cd016e01fc3998e0306fe1de2003c001023a000c53986470e4229ac003807f016e243444588ff10ce40c45234007800607744fc856103ea00041c48021023a29cc323872114d60e1c5118a5107de249447e88ff107e222c46e890d13a22d1405b84472072077c88f8a47047e1da4083832315de05fc52b8803042d0016000811d0c8e1c84060803e8007001400083670042000c16e80eb000e0fcc0e989f6800f000400182dd01d60d9c010800707e6074c04a40038012000408e80030e42259c47f88dd000200743aa4009804a00041b380210012052400881d30bda107c177801300161dbc818800c802700041b38021074e04741f98a070e42191c381401180020d9c0108009029217b408e801104aa0b7439287331ab900460008367004200240a485ed00220e9c69f841f01b5004607582df000a107c5068037000f21d4003400b87e6281a004c3a106ce00042b0800900161e342e7400b88f61bb404e8034801300241d0800500020d9c01083a714ca)) (q (ReplayFast.packedGroup 1 0x29cc00283890012223c0038149000200842f6865d000604741f98fdd025611d40398a23148e03441c0836f10221e0439b80228013000408e800314e6) (ReplayFast.packedGroup 0 0x154800314d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28880 : (runProg 6 (evenMask 217) (s28880,get4 s28880 0) p28880).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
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
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h52 h56 h60 h64 h72 h78 h80 h84 h103 h120 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s28880 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3417,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z926,(R (R Z4777 u8 8) u72 72),Z926,Z926⟩,⟨(R u29 Z1555 29),Z6837,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2270,(R Z7821 u52 52),Z2270,Z2270⟩⟩,⟨⟨Z141,Z3652,Z141,Z141⟩,⟨Z1138,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1138,Z1138⟩,⟨Z1811,Z7267,Z1811,Z1811⟩,Z2475⟩,⟨⟨(R u65 Z447 65),Z3878,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1292 93),(R Z5227 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1954,Z7559,Z1954,Z1954⟩,(R (R Z2677 u84 84) u120 120)⟩,⟨⟨(R u16 Z576 16),(R Z4247 u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1410,(R Z5645 u126 126),Z1410,Z1410⟩,⟨Z2170,Z7701,Z2170,Z2170⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3505,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z984 u84 84),(R (R Z4801 u8 8) u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u16 Z1623 16),(R Z6871 u52 52),(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u45 Z2299 45)⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3710,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1173,Z4925,Z1173,Z1173⟩,⟨Z1836,Z7351,Z1836,Z1836⟩,(R u113 Z2508 113)⟩,⟨⟨(R u78 Z498 78),(R (R Z3996 u8 8) u72 72),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1332,(R Z5286 u103 103),Z1332,Z1332⟩,⟨Z1976,Z7585,Z1976,Z1976⟩,(R u56 Z2748 56)⟩,⟨⟨Z606,Z4515,Z606,Z606⟩,⟨(R u60 Z1428 60),(R Z6629 u52 52),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2198,Z7724,Z2198,Z2198⟩,(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3568,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1044 29),(R (R Z4821 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7019,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u45 Z2332 45)⟩,⟨⟨(R u78 Z281 78),Z3756,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1196,Z4981,Z1196,Z1196⟩,⟨Z1859,Z7502,Z1859,Z1859⟩,(R u49 Z2530 49)⟩,⟨⟨Z537,(R (R (R Z4019 u8 8) u72 72) u103 103),Z537,Z537⟩,⟨Z1354,(R Z5357 u84 84),Z1354,Z1354⟩,⟨(R u56 Z2036 56),(R Z7637 u52 52),(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R u127 Z2831 127)⟩,⟨⟨Z724,Z4595,Z724,Z724⟩,⟨(R u29 Z1468 29),(R Z6773 u52 52),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2225,(R Z7754 u52 52),Z2225,Z2225⟩,(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3616,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1117,(R (R Z4843 u8 8) u72 72),Z1117,Z1117⟩,⟨Z1755,Z7148,Z1755,Z1755⟩,(R u45 Z2397 45)⟩,⟨⟨(R Z325 u8 8),Z3854,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R Z1222 u8 8),(R (R Z5034 u103 103) u126 126),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u109 Z1905 109),(R Z7525 u52 52),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u49 Z2588 49)⟩,⟨⟨Z558,Z4071,Z558,Z558⟩,⟨Z1390,Z5489,Z1390,Z1390⟩,⟨(R u109 Z2110 109),(R Z7673 u52 52),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R (R Z4741 u8 8) u72 72),(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z6818,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨Z2246,Z7789,Z2246,Z2246⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3427,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z933 u84 84),(R (R (R Z4784 u8 8) u72 72) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1567 29),Z6845,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2277,(R Z7833 u52 52),Z2277,Z2277⟩⟩,⟨⟨(R Z162 u8 8),Z3672,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1144,(R (R (R Z4874 u8 8) u72 72) u126 126),Z1144,Z1144⟩,⟨Z1815,(R Z7286 u64 64),Z1815,Z1815⟩,(R Z2484 u80 80)⟩,⟨⟨Z475,(R (R Z3975 u8 8) u72 72),Z475,Z475⟩,⟨Z1309,Z5240,Z1309,Z1309⟩,⟨Z1961,Z7570,Z1961,Z1961⟩,Z2681⟩,⟨⟨Z580,Z4331,Z580,Z580⟩,⟨Z1414,(R Z5700 u126 126),Z1414,Z1414⟩,⟨Z2178,(R Z7706 u52 52),Z2178,Z2178⟩,(R u127 Z3037 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3528,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z990,(R (R (R Z4805 u8 8) u72 72) u103 103),Z990,Z990⟩,⟨Z1647,Z6876,Z1647,Z1647⟩,(R u45 Z2306 45)⟩,⟨⟨(R u65 Z221 65),Z3718,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1179,(R Z4938 u84 84),Z1179,Z1179⟩,⟨Z1847,(R Z7376 u64 64),Z1847,Z1847⟩,(R u113 Z2512 113)⟩,⟨⟨(R u78 Z503 78),(R (R Z4002 u8 8) u72 72),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1337,(R Z5301 u126 126),Z1337,Z1337⟩,⟨Z1989,Z7607,Z1989,Z1989⟩,Z2770⟩,⟨⟨(R Z613 u80 80),Z4531,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u60 Z1433 60),Z6734,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2210,Z7733,Z2210,Z2210⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1076 93),(R (R Z4828 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1723,Z7083,Z1723,Z1723⟩,(R u109 Z2356 109)⟩,⟨⟨(R u78 Z291 78),Z3761,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1200,Z4985,Z1200,Z1200⟩,⟨Z1863,(R Z7506 u52 52),Z1863,Z1863⟩,(R u113 Z2550 113)⟩,⟨⟨Z543,(R (R Z4024 u8 8) u72 72),Z543,Z543⟩,⟨Z1358,(R (R Z5388 u84 84) u126 126),Z1358,Z1358⟩,⟨(R u56 Z2047 56),Z7641,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u56 Z2850 56)⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z4627 u103 103),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1472 29),Z6798,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2232,Z7761,Z2232,Z2232⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3632,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1121,(R (R Z4850 u8 8) u72 72),Z1121,Z1121⟩,⟨Z1761,Z7165,Z1761,Z1761⟩,(R u127 (R u109 Z2420 109) 127)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3860,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z5042,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1924,(R Z7540 u52 52),Z1924,Z1924⟩,(R u113 Z2602 113)⟩,⟨⟨Z562,Z4083,Z562,Z562⟩,⟨Z1394,Z5515,Z1394,Z1394⟩,⟨Z2133,Z7678,Z2133,Z2133⟩,Z2946⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4745 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1504 29),Z6822,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u60 Z2250 60),(R Z7803 u52 52),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z943,(R (R (R Z4789 u8 8) u72 72) u84 84),Z943,Z943⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z6857 u52 52),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2286,(R Z7840 u52 52),Z2286,Z2286⟩⟩,⟨⟨(R Z166 u8 8),Z3682,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1148,(R (R (R (R Z4881 u8 8) u72 72) u103 103) u126 126),Z1148,Z1148⟩,⟨Z1820,(R Z7326 u52 52),Z1820,Z1820⟩,(R u49 Z2490 49)⟩,⟨⟨(R Z485 u14 14),(R (R Z3983 u8 8) u72 72),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1321,Z5252,Z1321,Z1321⟩,⟨Z1967,Z7574,Z1967,Z1967⟩,(R u113 Z2719 113)⟩,⟨⟨Z585,(R Z4363 u126 126),Z585,Z585⟩,⟨(R u60 Z1420 60),(R Z5736 u126 126),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2183,Z7713,Z2183,Z2183⟩,(R u127 Z3044 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3538,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z995,(R (R (R Z4811 u8 8) u72 72) u126 126),Z995,Z995⟩,⟨(R Z1656 u80 80),Z6951,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u109 Z2315 109)⟩,⟨⟨(R u65 Z233 65),Z3725,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1183,(R Z4947 u84 84),Z1183,Z1183⟩,⟨Z1851,(R Z7397 u64 64),Z1851,Z1851⟩,(R u113 Z2516 113)⟩,⟨⟨Z518,(R (R Z4008 u8 8) u72 72),Z518,Z518⟩,⟨Z1345,(R Z5318 u84 84),Z1345,Z1345⟩,⟨Z1999,(R Z7621 u52 52),Z1999,Z1999⟩,(R Z2783 u120 120)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4556,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1445,(R Z6742 u52 52),Z1445,Z1445⟩,⟨Z2214,Z7738,Z2214,Z2214⟩,Z3183⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3586,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1088 93),(R (R Z4832 u8 8) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1735,(R Z7101 u52 52),Z1735,Z1735⟩,(R u109 (R u78 Z2362 78) 109)⟩,⟨⟨Z300,Z3773,Z300,Z300⟩,⟨(R u56 Z1205 56),Z5003,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1867,Z7510,Z1867,Z1867⟩,(R u113 Z2554 113)⟩,⟨⟨Z547,(R (R Z4031 u8 8) u72 72),Z547,Z547⟩,⟨Z1369,Z5432,Z1369,Z1369⟩,⟨(R (R Z2078 u72 72) u103 103),Z7655,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨(R Z776 u77 77),(R Z4703 u126 126),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1479 29),Z6802,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2237,Z7773,Z2237,Z2237⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3639,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1127,(R (R Z4854 u8 8) u72 72),Z1127,Z1127⟩,⟨Z1770,Z7215,Z1770,Z1770⟩,(R u16 Z2442 16)⟩,⟨⟨(R Z352 u103 103),Z3864,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1254,(R (R Z5206 u84 84) u126 126),Z1254,Z1254⟩,⟨Z1940,Z7544,Z1940,Z1940⟩,(R u113 Z2612 113)⟩,⟨⟨(R u16 Z566 16),Z4099,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1401,Z5593,Z1401,Z1401⟩,⟨Z2151,Z7689,Z2151,Z2151⟩,(R u60 Z2962 60)⟩,⟨⟨Z883,(R (R Z4769 u8 8) u72 72),Z883,Z883⟩,⟨(R u93 Z1527 93),Z6829,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2255,(R (R Z7807 u52 52) u64 64),Z2255,Z2255⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z962,(R (R (R Z4794 u8 8) u72 72) u84 84),Z962,Z962⟩,⟨(R u93 Z1593 93),Z6864,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2293 u124 124),(R Z7848 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3691,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1167,(R (R Z4889 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1827,Z7344,Z1827,Z1827⟩,(R u49 Z2498 49)⟩,⟨⟨(R u78 Z491 78),(R (R Z3990 u8 8) u72 72),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1328,(R Z5266 u126 126),Z1328,Z1328⟩,⟨Z1972,Z7581,Z1972,Z1972⟩,Z2734⟩,⟨⟨Z599,Z4427,Z599,Z599⟩,⟨Z1424,Z5838,Z1424,Z1424⟩,⟨Z2187,(R Z7719 u52 52),Z2187,Z2187⟩,(R u60 Z3062 60)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3547,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1003,(R (R Z4816 u8 8) u72 72),Z1003,Z1003⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6982,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨⟨Z257,Z3735,Z257,Z257⟩,⟨Z1190,Z4959,Z1190,Z1190⟩,⟨Z1855,Z7494,Z1855,Z1855⟩,(R u113 Z2521 113)⟩,⟨⟨Z531,(R (R Z4012 u8 8) u72 72),Z531,Z531⟩,⟨Z1349,(R Z5341 u84 84),Z1349,Z1349⟩,⟨Z2030,Z7633,Z2030,Z2030⟩,(R u56 Z2797 56)⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R Z4583 u126 126),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R Z1462 u124 124),(R Z6758 u52 52),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2220,Z7745,Z2220,Z2220⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3596,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1107,(R (R Z4839 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1750,(R Z7122 u52 52),Z1750,Z1750⟩,(R u45 Z2384 45)⟩,⟨⟨Z320,Z3827,Z320,Z320⟩,⟨Z1212,Z5022,Z1212,Z1212⟩,⟨Z1871,(R Z7516 u52 52),Z1871,Z1871⟩,(R u113 Z2558 113)⟩,⟨⟨Z554,(R (R (R Z4044 u8 8) u72 72) u126 126),Z554,Z554⟩,⟨Z1384,Z5454,Z1384,Z1384⟩,⟨(R (R Z2082 u72 72) u120 120),Z7662,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u16 Z796 16),(R (R Z4737 u8 8) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1486 93),Z6811,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2241,(R Z7781 u64 64),Z2241,Z2241⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3645,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1134,(R (R Z4861 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1789,Z7245,Z1789,Z1789⟩,Z2467⟩,⟨⟨(R u65 Z434 65),Z3874,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1267 29),Z5215,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1948,(R Z7552 u52 52),Z1948,Z1948⟩,(R u113 Z2616 113)⟩,⟨⟨(R u16 Z570 16),Z4203,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1406,Z5601,Z1406,Z1406⟩,⟨Z2158,Z7694,Z2158,Z2158⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z904,(R (R Z4773 u8 8) u72 72),Z904,Z904⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z6833 u52 52),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u60 Z2261 60),(R Z7816 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3418,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z930 u84 84),(R (R Z4778 u8 8) u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1556 29),Z6841,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2272,Z7824,Z2272,Z2272⟩⟩,⟨⟨Z155,Z3654,Z155,Z155⟩,⟨Z1140,(R (R Z4869 u8 8) u72 72),Z1140,Z1140⟩,⟨(R Z1812 u103 103),Z7275,(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2478⟩,⟨⟨(R u65 Z452 65),Z3879,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1293 93),Z5228,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1956,Z7567,Z1956,Z1956⟩,(R (R Z2678 u84 84) u124 124)⟩,⟨⟨(R u16 Z577 16),(R Z4254 u84 84),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1411,Z5656,Z1411,Z1411⟩,⟨Z2171,Z7702,Z2171,Z2171⟩,(R u60 Z3002 60)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3506,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z985 u84 84),(R (R Z4802 u8 8) u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1628 u64 64),(R Z6872 u52 52),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u45 Z2301 45)⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3712,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1175,Z4930,Z1175,Z1175⟩,⟨(R Z1839 u52 52),(R Z7352 u64 64),(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u113 Z2509 113)⟩,⟨⟨Z499,(R (R Z3998 u8 8) u72 72),Z499,Z499⟩,⟨Z1333,Z5292,Z1333,Z1333⟩,⟨Z1983,(R Z7591 u52 52),Z1983,Z1983⟩,(R u56 Z2749 56)⟩,⟨⟨Z607,Z4519,Z607,Z607⟩,⟨(R u60 Z1429 60),Z6681,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2199,Z7725,Z2199,Z2199⟩,(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3570,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1056 29),(R (R (R Z4824 u8 8) u72 72) u126 126),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7022 u52 52),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u45 Z2334 45)⟩,⟨⟨(R u78 Z282 78),Z3758,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1197,Z4982,Z1197,Z1197⟩,⟨Z1860,Z7503,Z1860,Z1860⟩,(R u49 Z2531 49)⟩,⟨⟨Z539,(R (R (R Z4020 u8 8) u72 72) u103 103),Z539,Z539⟩,⟨Z1355,(R Z5358 u84 84),Z1355,Z1355⟩,⟨(R u56 Z2038 56),Z7638,(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R u16 Z729 16),Z4603,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1469 29),Z6793,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2229,(R Z7756 u52 52),Z2229,Z2229⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3617,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1118,(R (R Z4844 u8 8) u72 72),Z1118,Z1118⟩,⟨Z1756,(R Z7151 u64 64),Z1756,Z1756⟩,(R u109 Z2409 109)⟩,⟨⟨Z340,Z3856,Z340,Z340⟩,⟨Z1229,Z5036,Z1229,Z1229⟩,⟨(R u109 Z1906 109),Z7531,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u49 Z2589 49)⟩,⟨⟨Z559,Z4075,Z559,Z559⟩,⟨Z1391,(R Z5501 u126 126),Z1391,Z1391⟩,⟨(R u109 Z2115 109),(R Z7674 u52 52),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4742 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1500,Z6819,Z1500,Z1500⟩,⟨Z2247,(R Z7797 u52 52),Z2247,Z2247⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3467,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z936,(R (R (R Z4785 u8 8) u72 72) u84 84),Z936,Z936⟩,⟨(R u93 Z1580 93),(R Z6850 u52 52),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2279,(R Z7834 u52 52),Z2279,Z2279⟩⟩,⟨⟨(R Z163 u8 8),Z3675,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1145,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1145,Z1145⟩,⟨(R Z1817 u103 103),Z7308,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z2485 u80 80)⟩,⟨⟨(R Z480 u14 14),(R (R Z3976 u8 8) u72 72),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1311,Z5241,Z1311,Z1311⟩,⟨Z1962,Z7571,Z1962,Z1962⟩,(R u49 Z2682 49)⟩,⟨⟨(R u16 Z582 16),Z4336,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1416,(R Z5715 u126 126),Z1416,Z1416⟩,⟨Z2179,Z7707,Z2179,Z2179⟩,(R u127 Z3038 127)⟩⟩,⟨⟨⟨Z35,Z3531,Z35,Z35⟩,⟨Z991,(R (R Z4806 u8 8) u72 72),Z991,Z991⟩,⟨Z1650,(R Z6877 u64 64),Z1650,Z1650⟩,(R u45 Z2312 45)⟩,⟨⟨(R u65 Z226 65),Z3719,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1180,(R Z4939 u84 84),Z1180,Z1180⟩,⟨Z1848,(R Z7377 u52 52),Z1848,Z1848⟩,(R u113 Z2513 113)⟩,⟨⟨(R u78 Z504 78),(R (R Z4005 u8 8) u72 72),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1341,(R Z5305 u126 126),Z1341,Z1341⟩,⟨Z1994,(R Z7612 u52 52),Z1994,Z1994⟩,Z2779⟩,⟨⟨(R Z614 u80 80),(R Z4546 u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1434,Z6735,Z1434,Z1434⟩,⟨Z2211,Z7734,Z2211,Z2211⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3577,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1077 93),(R (R Z4829 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1729,Z7087,Z1729,Z1729⟩,(R u109 Z2357 109)⟩,⟨⟨Z292,Z3762,Z292,Z292⟩,⟨Z1201,(R Z4989 u126 126),Z1201,Z1201⟩,⟨Z1864,Z7507,Z1864,Z1864⟩,(R u113 Z2551 113)⟩,⟨⟨Z544,(R (R Z4025 u8 8) u72 72),Z544,Z544⟩,⟨Z1359,(R (R Z5401 u84 84) u126 126),Z1359,Z1359⟩,⟨(R Z2052 u8 8),(R Z7646 u52 52),(R Z2052 u8 8),(R Z2052 u8 8)⟩,(R u56 Z2856 56)⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4651,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u29 Z1473 29),Z6799,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2233,(R Z7762 u64 64),Z2233,Z2233⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3633,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1122,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1122,Z1122⟩,⟨Z1762,Z7181,Z1762,Z1762⟩,(R u109 Z2421 109)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3861,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5195 u84 84),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1930,Z7541,Z1930,Z1930⟩,(R u113 Z2603 113)⟩,⟨⟨Z563,Z4087,Z563,Z563⟩,⟨Z1395,(R Z5519 u126 126),Z1395,Z1395⟩,⟨Z2136,Z7679,Z2136,Z2136⟩,(R u60 Z2950 60)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4746 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1505 29),(R Z6823 u52 52),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2251,(R Z7804 u52 52),Z2251,Z2251⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z957,(R (R (R Z4790 u8 8) u72 72) u84 84),Z957,Z957⟩,⟨(R u93 Z1590 93),Z6858,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2289 u124 124),Z7844,(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨(R Z167 u8 8),Z3684,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1154,(R (R Z4883 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1822,Z7334,Z1822,Z1822⟩,(R u49 Z2492 49)⟩,⟨⟨(R u78 Z486 78),(R (R Z3984 u8 8) u72 72),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1322,Z5253,Z1322,Z1322⟩,⟨Z1968,Z7578,Z1968,Z1968⟩,(R u113 Z2720 113)⟩,⟨⟨Z593,(R Z4364 u126 126),Z593,Z593⟩,⟨Z1421,Z5797,Z1421,Z1421⟩,⟨Z2184,Z7715,Z2184,Z2184⟩,(R Z3049 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3540,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z997,(R (R Z4813 u8 8) u72 72),Z997,Z997⟩,⟨(R Z1657 u80 80),(R Z6965 u52 52),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u109 Z2318 109)⟩,⟨⟨(R u65 Z239 65),Z3726,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1184,(R (R Z4950 u84 84) u126 126),Z1184,Z1184⟩,⟨Z1852,Z7489,Z1852,Z1852⟩,(R u113 Z2517 113)⟩,⟨⟨Z519,(R (R Z4009 u8 8) u72 72),Z519,Z519⟩,⟨Z1346,(R Z5322 u84 84),Z1346,Z1346⟩,⟨Z2000,(R (R Z7622 u52 52) u64 64),Z2000,Z2000⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨(R u78 Z714 78),(R Z4559 u103 103),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1451,Z6748,Z1451,Z1451⟩,⟨Z2217,(R Z7740 u64 64),Z2217,Z2217⟩,(R u127 Z3242 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1091,(R (R Z4833 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1736,Z7107,Z1736,Z1736⟩,(R u109 (R u78 Z2364 78) 109)⟩,⟨⟨Z314,Z3774,Z314,Z314⟩,⟨Z1206,(R Z5004 u103 103),Z1206,Z1206⟩,⟨Z1868,(R Z7511 u64 64),Z1868,Z1868⟩,(R u113 Z2555 113)⟩,⟨⟨Z548,(R (R Z4032 u8 8) u72 72),Z548,Z548⟩,⟨Z1375,Z5433,Z1375,Z1375⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z7658,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R (R u56 (R Z2865 u52 52) 56) u64 64)⟩,⟨⟨(R u16 Z783 16),(R (R Z4734 u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1483 29),Z6806,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2238,(R Z7776 u52 52),Z2238,Z2238⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3641,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1128,(R (R (R Z4857 u8 8) u72 72) u126 126),Z1128,Z1128⟩,⟨Z1786,Z7233,Z1786,Z1786⟩,(R u16 Z2453 16)⟩,⟨⟨(R u1 Z408 1),Z3866,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1255 29),Z5209,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1943,(R Z7545 u64 64),Z1943,Z1943⟩,(R u113 Z2613 113)⟩,⟨⟨Z567,Z4103,Z567,Z567⟩,⟨Z1402,Z5598,Z1402,Z1402⟩,⟨Z2152,Z7690,Z2152,Z2152⟩,Z2965⟩,⟨⟨Z894,(R (R Z4770 u8 8) u72 72),Z894,Z894⟩,⟨(R u93 Z1528 93),Z6830,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u60 Z2256 60),Z7809,(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z979,(R (R (R (R Z4797 u8 8) u72 72) u84 84) u126 126),Z979,Z979⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6866,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R Z2294 u124 124)⟩,⟨⟨(R Z189 u72 72),Z3696,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1170,(R (R (R Z4892 u8 8) u72 72) u126 126),Z1170,Z1170⟩,⟨Z1829,Z7346,Z1829,Z1829⟩,(R u49 Z2505 49)⟩,⟨⟨(R u78 Z492 78),(R (R Z3991 u8 8) u72 72),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1329,(R Z5277 u103 103),Z1329,Z1329⟩,⟨Z1973,(R Z7582 u52 52),Z1973,Z1973⟩,(R u56 Z2737 56)⟩,⟨⟨Z600,Z4431,Z600,Z600⟩,⟨Z1425,(R Z5845 u126 126),Z1425,Z1425⟩,⟨Z2188,(R Z7720 u52 52),Z2188,Z2188⟩,(R u60 Z3068 60)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3550,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1006,(R (R Z4817 u8 8) u72 72),Z1006,Z1006⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6984,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2329⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3737,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1192,(R Z4964 u126 126),Z1192,Z1192⟩,⟨Z1856,(R Z7495 u52 52),Z1856,Z1856⟩,Z2522⟩,⟨⟨Z533,(R (R Z4014 u8 8) u72 72),Z533,Z533⟩,⟨Z1350,(R Z5345 u84 84),Z1350,Z1350⟩,⟨Z2031,Z7634,Z2031,Z2031⟩,Z2803⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R Z4584 u126 126),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R (R Z1463 u84 84) u124 124),Z6759,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2221,(R Z7748 u52 52),Z2221,Z2221⟩,(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3613,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1108,(R (R Z4840 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1751,Z7124,Z1751,Z1751⟩,(R u45 Z2386 45)⟩,⟨⟨(R Z321 u8 8),Z3828,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u56 Z1214 56),(R Z5027 u126 126),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u45 Z1873 45),Z7517,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2574⟩,⟨⟨Z555,Z4055,Z555,Z555⟩,⟨Z1385,(R Z5456 u103 103),Z1385,Z1385⟩,⟨Z2083,(R Z7667 u52 52),Z2083,Z2083⟩,(R u49 Z2901 49)⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R (R Z4738 u8 8) u72 72),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R u93 Z1489 93),(R Z6812 u52 52),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2242,(R Z7782 u52 52),Z2242,Z2242⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3647,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1135,(R (R Z4862 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1799,(R Z7259 u52 52),Z1799,Z1799⟩,Z2469⟩,⟨⟨(R u65 Z440 65),Z3875,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1281 93),Z5216,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1949,(R Z7555 u52 52),Z1949,Z1949⟩,(R u113 Z2617 113)⟩,⟨⟨(R u16 Z572 16),Z4211,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1407,(R Z5606 u126 126),Z1407,Z1407⟩,⟨Z2159,Z7697,Z2159,Z2159⟩,(R Z2996 u124 124)⟩,⟨⟨Z906,(R (R Z4774 u8 8) u72 72),Z906,Z906⟩,⟨(R u93 (R u78 Z1534 78) 93),Z6834,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u60 Z2262 60),(R Z7818 u52 52),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3422,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z931 u84 84),(R (R Z4779 u8 8) u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1564 29),(R Z6842 u52 52),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2273,Z7825,Z2273,Z2273⟩⟩,⟨⟨Z157,Z3656,Z157,Z157⟩,⟨Z1142,(R (R Z4870 u8 8) u72 72),Z1142,Z1142⟩,⟨(R Z1813 u103 103),(R Z7278 u52 52),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2482⟩,⟨⟨(R Z455 u77 77),Z3881,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1304,Z5230,Z1304,Z1304⟩,⟨Z1957,Z7568,Z1957,Z1957⟩,(R (R (R Z2679 u84 84) u120 120) u124 124)⟩,⟨⟨(R u16 Z578 16),Z4319,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1412,Z5658,Z1412,Z1412⟩,⟨Z2175,Z7703,Z2175,Z2175⟩,(R u60 Z3009 60)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3512,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z986 u84 84),(R (R Z4803 u8 8) u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1637,(R (R Z6873 u52 52) u64 64),Z1637,Z1637⟩,(R u45 Z2302 45)⟩,⟨⟨Z194,Z3715,Z194,Z194⟩,⟨Z1177,Z4932,Z1177,Z1177⟩,⟨Z1845,Z7357,Z1845,Z1845⟩,(R u113 Z2510 113)⟩,⟨⟨Z501,(R (R Z3999 u8 8) u72 72),Z501,Z501⟩,⟨Z1335,(R Z5296 u126 126),Z1335,Z1335⟩,⟨Z1984,(R Z7599 u52 52),Z1984,Z1984⟩,(R u56 Z2750 56)⟩,⟨⟨Z611,(R Z4523 u103 103),Z611,Z611⟩,⟨(R u60 Z1431 60),Z6683,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2203,(R Z7726 u64 64),Z2203,Z2203⟩,(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1057 29),(R (R Z4826 u8 8) u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7029,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u45 Z2335 45)⟩,⟨⟨Z283,Z3759,Z283,Z283⟩,⟨Z1198,(R Z4983 u103 103),Z1198,Z1198⟩,⟨Z1861,Z7504,Z1861,Z1861⟩,(R u49 Z2532 49)⟩,⟨⟨Z541,(R (R Z4022 u8 8) u72 72),Z541,Z541⟩,⟨Z1356,(R Z5363 u84 84),Z1356,Z1356⟩,⟨(R u56 Z2042 56),Z7639,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u56 Z2843 56)⟩,⟨⟨Z750,(R Z4615 u126 126),Z750,Z750⟩,⟨(R u29 Z1470 29),Z6794,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2230,(R (R Z7758 u52 52) u64 64),Z2230,Z2230⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3619,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1119,(R (R (R Z4847 u8 8) u72 72) u126 126),Z1119,Z1119⟩,⟨Z1759,(R Z7152 u52 52),Z1759,Z1759⟩,(R u127 (R u109 Z2411 109) 127)⟩,⟨⟨Z343,Z3858,Z343,Z343⟩,⟨(R (R Z1248 u72 72) u84 84),Z5037,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u109 Z1917 109),(R Z7533 u52 52),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u49 Z2590 49)⟩,⟨⟨Z560,Z4079,Z560,Z560⟩,⟨Z1392,Z5509,Z1392,Z1392⟩,⟨(R u109 Z2116 109),(R Z7675 u52 52),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4743 u8 8) u72 72) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1501 29),Z6820,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u60 Z2248 60),Z7798,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3471,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,(R (R (R Z4787 u8 8) u72 72) u84 84),Z941,Z941⟩,⟨(R u93 Z1581 93),Z6851,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2281,(R Z7835 u52 52),Z2281,Z2281⟩⟩,⟨⟨(R Z164 u8 8),Z3677,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1146,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1146,Z1146⟩,⟨Z1818,Z7312,Z1818,Z1818⟩,(R Z2486 u80 80)⟩,⟨⟨(R Z481 u14 14),(R (R Z3981 u8 8) u72 72),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1315,Z5242,Z1315,Z1315⟩,⟨Z1963,(R Z7572 u52 52),Z1963,Z1963⟩,(R u113 Z2708 113)⟩,⟨⟨(R u16 Z583 16),(R Z4339 u103 103),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u60 Z1417 60),(R (R Z5730 u103 103) u126 126),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2180,Z7709,Z2180,Z2180⟩,(R u127 Z3042 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3534,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z992,(R (R Z4807 u8 8) u72 72),Z992,Z992⟩,⟨(R Z1653 u80 80),Z6947,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u109 Z2313 109)⟩,⟨⟨(R u65 Z227 65),Z3721,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1181,(R Z4941 u84 84),Z1181,Z1181⟩,⟨Z1849,(R Z7383 u52 52),Z1849,Z1849⟩,(R u113 Z2514 113)⟩,⟨⟨Z509,(R (R Z4006 u8 8) u72 72),Z509,Z509⟩,⟨Z1343,(R Z5316 u84 84),Z1343,Z1343⟩,⟨Z1996,Z7615,Z1996,Z1996⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨(R Z616 u80 80),(R Z4547 u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1440,Z6736,Z1440,Z1440⟩,⟨Z2212,(R Z7735 u52 52),Z2212,Z2212⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3578,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1082 93),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1733,(R Z7089 u52 52),Z1733,Z1733⟩,(R u109 (R u78 Z2359 78) 109)⟩,⟨⟨(R u78 Z293 78),Z3763,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1202,Z4991,Z1202,Z1202⟩,⟨Z1865,Z7508,Z1865,Z1865⟩,(R u113 Z2552 113)⟩,⟨⟨Z545,(R (R Z4027 u8 8) u72 72),Z545,Z545⟩,⟨Z1360,(R (R Z5410 u84 84) u126 126),Z1360,Z1360⟩,⟨Z2067,Z7653,Z2067,Z2067⟩,(R (R u56 (R Z2861 u52 52) 56) u64 64)⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z4667 u126 126),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u29 Z1474 29),(R Z6800 u52 52),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2235,(R Z7770 u52 52),Z2235,Z2235⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3635,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1124,(R (R Z4852 u8 8) u72 72),Z1124,Z1124⟩,⟨Z1763,Z7203,Z1763,Z1763⟩,(R u127 (R u109 Z2424 109) 127)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3862,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R Z5196 u84 84),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1936,Z7542,Z1936,Z1936⟩,(R u113 Z2604 113)⟩,⟨⟨Z564,(R Z4091 u103 103),Z564,Z564⟩,⟨Z1396,(R Z5570 u126 126),Z1396,Z1396⟩,⟨Z2144,Z7680,Z2144,Z2144⟩,(R u60 Z2958 60)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4749 u8 8) u72 72) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1507 29),Z6824,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u60 Z2252 60),(R Z7805 u52 52),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z959,(R (R (R Z4792 u8 8) u72 72) u84 84),Z959,Z959⟩,⟨(R u93 Z1591 93),Z6860,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2291 u124 124),Z7846,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z176,Z3688,Z176,Z176⟩,⟨Z1155,(R (R Z4884 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1823,Z7336,Z1823,Z1823⟩,(R u49 Z2493 49)⟩,⟨⟨Z488,(R (R (R Z3986 u8 8) u72 72) u84 84),Z488,Z488⟩,⟨Z1323,Z5259,Z1323,Z1323⟩,⟨Z1969,Z7579,Z1969,Z1969⟩,(R u113 Z2726 113)⟩,⟨⟨Z594,Z4379,Z594,Z594⟩,⟨(R u60 Z1422 60),(R Z5800 u126 126),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2185,Z7716,Z2185,Z2185⟩,(R u60 Z3055 60)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3543,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1000,(R (R Z4814 u8 8) u72 72),Z1000,Z1000⟩,⟨(R Z1658 u80 80),Z6971,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u109 Z2319 109)⟩,⟨⟨(R Z244 u77 77),Z3729,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1186,Z4956,Z1186,Z1186⟩,⟨Z1853,Z7490,Z1853,Z1853⟩,(R u113 Z2518 113)⟩,⟨⟨Z522,(R (R Z4010 u8 8) u72 72),Z522,Z522⟩,⟨Z1347,(R (R Z5325 u84 84) u126 126),Z1347,Z1347⟩,⟨Z2001,Z7625,Z2001,Z2001⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨(R u78 Z715 78),Z4563,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R Z1460 u84 84),Z6753,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2218,(R Z7742 u52 52),Z2218,Z2218⟩,(R u127 Z3245 127)⟩⟩,⟨⟨⟨Z87,Z3591,Z87,Z87⟩,⟨Z1095,(R (R (R Z4836 u8 8) u72 72) u126 126),Z1095,Z1095⟩,⟨Z1737,(R Z7112 u52 52),Z1737,Z1737⟩,Z2382⟩,⟨⟨Z315,Z3823,Z315,Z315⟩,⟨(R u56 Z1208 56),Z5007,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1869,Z7514,Z1869,Z1869⟩,(R u113 Z2556 113)⟩,⟨⟨Z550,(R (R (R Z4042 u8 8) u72 72) u126 126),Z550,Z550⟩,⟨Z1380,Z5434,Z1380,Z1380⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z7660,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R (R u56 (R Z2866 u52 52) 56) u64 64)⟩,⟨⟨(R u16 Z784 16),(R (R (R Z4735 u8 8) u72 72) u84 84),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1484 93),Z6807,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2239,Z7777,Z2239,Z2239⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3642,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1132,(R (R Z4859 u8 8) u72 72),Z1132,Z1132⟩,⟨Z1787,Z7241,Z1787,Z1787⟩,(R Z2456 u64 64)⟩,⟨⟨(R u1 Z420 1),Z3868,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1260 29),Z5211,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1945,(R Z7546 u52 52),Z1945,Z1945⟩,(R u113 Z2614 113)⟩,⟨⟨Z568,(R Z4115 u126 126),Z568,Z568⟩,⟨Z1403,Z5599,Z1403,Z1403⟩,⟨Z2156,(R Z7691 u52 52),Z2156,Z2156⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z897,(R (R Z4771 u8 8) u72 72),Z897,Z897⟩,⟨(R u93 (R u78 Z1529 78) 93),Z6831,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u60 Z2258 60),Z7810,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3501,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z980,(R (R Z4799 u8 8) u72 72),Z980,Z980⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z6869 u52 52),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u45 Z2297 45)⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3707,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1171,(R (R (R Z4896 u8 8) u72 72) u126 126),Z1171,Z1171⟩,⟨Z1831,(R Z7347 u52 52),Z1831,Z1831⟩,(R u113 Z2506 113)⟩,⟨⟨(R u78 Z496 78),(R (R Z3992 u8 8) u72 72),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1330,Z5278,Z1330,Z1330⟩,⟨Z1974,Z7583,Z1974,Z1974⟩,(R u56 Z2738 56)⟩,⟨⟨Z601,Z4435,Z601,Z601⟩,⟨(R u60 Z1426 60),Z6473,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2189,(R Z7721 u52 52),Z2189,Z2189⟩,(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3564,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1013 u52 52),(R (R Z4819 u8 8) u72 72),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6985,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u45 Z2330 45)⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3738,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1193,Z4979,Z1193,Z1193⟩,⟨Z1857,Z7496,Z1857,Z1857⟩,(R u49 Z2527 49)⟩,⟨⟨Z534,(R (R Z4015 u8 8) u72 72),Z534,Z534⟩,⟨Z1352,(R Z5347 u84 84),Z1352,Z1352⟩,⟨Z2032,Z7635,Z2032,Z2032⟩,Z2806⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R Z4591 u103 103),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R (R Z1464 u84 84) u124 124),Z6768,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2223,Z7749,Z2223,Z2223⟩,(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1111,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1111,Z1111⟩,⟨Z1752,(R Z7131 u52 52),Z1752,Z1752⟩,(R u45 Z2393 45)⟩,⟨⟨(R Z322 u8 8),Z3829,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u56 Z1216 56),(R Z5030 u103 103),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u45 Z1879 45),Z7518,(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2575⟩,⟨⟨Z556,Z4056,Z556,Z556⟩,⟨Z1388,(R Z5471 u126 126),Z1388,Z1388⟩,⟨(R u45 Z2084 45),Z7668,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R (R Z4739 u8 8) u72 72),(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨(R u93 Z1490 93),Z6813,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2243,(R Z7784 u52 52),Z2243,Z2243⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3649,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1136,(R (R Z4863 u8 8) u72 72),Z1136,Z1136⟩,⟨Z1800,Z7260,Z1800,Z1800⟩,Z2472⟩,⟨⟨(R u65 Z441 65),Z3876,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1286 93),(R Z5220 u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1951,(R (R Z7556 u52 52) u64 64),Z1951,Z1951⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z573,Z4212,Z573,Z573⟩,⟨Z1408,(R Z5623 u126 126),Z1408,Z1408⟩,⟨Z2164,Z7698,Z2164,Z2164⟩,(R Z2997 u126 126)⟩,⟨⟨Z907,(R (R Z4775 u8 8) u72 72),Z907,Z907⟩,⟨Z1553,Z6835,Z1553,Z1553⟩,⟨Z2264,(R Z7819 u52 52),Z2264,Z2264⟩,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3424,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z932 u84 84),(R (R (R Z4782 u8 8) u72 72) u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1565 29),Z6843,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2275,(R Z7826 u64 64),Z2275,Z2275⟩⟩,⟨⟨Z161,Z3671,Z161,Z161⟩,⟨Z1143,(R (R Z4871 u8 8) u72 72),Z1143,Z1143⟩,⟨(R Z1814 u103 103),Z7285,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R Z2483 u80 80)⟩,⟨⟨Z459,Z3946,Z459,Z459⟩,⟨Z1307,(R Z5239 u103 103),Z1307,Z1307⟩,⟨Z1960,Z7569,Z1960,Z1960⟩,(R (R (R Z2680 u84 84) u120 120) u124 124)⟩,⟨⟨Z579,Z4326,Z579,Z579⟩,⟨Z1413,Z5693,Z1413,Z1413⟩,⟨Z2177,Z7705,Z2177,Z2177⟩,(R Z3025 u63 63)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3527,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z988,(R (R Z4804 u8 8) u72 72),Z988,Z988⟩,⟨Z1643,Z6875,Z1643,Z1643⟩,(R u45 Z2303 45)⟩,⟨⟨(R u1 Z195 1),Z3716,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1178,(R Z4935 u126 126),Z1178,Z1178⟩,⟨Z1846,(R Z7364 u52 52),Z1846,Z1846⟩,(R u113 Z2511 113)⟩,⟨⟨(R u78 Z502 78),(R (R Z4000 u8 8) u72 72),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1336,Z5298,Z1336,Z1336⟩,⟨Z1987,(R Z7606 u52 52),Z1987,Z1987⟩,Z2754⟩,⟨⟨(R Z612 u80 80),Z4527,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u60 Z1432 60),(R Z6725 u52 52),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2209,(R Z7731 u64 64),Z2209,Z2209⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1070 93),(R (R Z4827 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1712,Z7082,Z1712,Z1712⟩,(R u45 Z2337 45)⟩,⟨⟨(R u78 Z290 78),Z3760,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1199,Z4984,Z1199,Z1199⟩,⟨Z1862,Z7505,Z1862,Z1862⟩,(R u113 Z2549 113)⟩,⟨⟨Z542,(R (R Z4023 u8 8) u72 72),Z542,Z542⟩,⟨Z1357,(R Z5368 u84 84),Z1357,Z1357⟩,⟨(R u56 Z2044 56),Z7640,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u56 Z2844 56)⟩,⟨⟨Z767,(R Z4616 u126 126),Z767,Z767⟩,⟨(R u29 Z1471 29),Z6795,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2231,Z7760,Z2231,Z2231⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3620,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1120,(R (R Z4849 u8 8) u72 72),Z1120,Z1120⟩,⟨Z1760,(R Z7158 u52 52),Z1760,Z1760⟩,(R u109 Z2412 109)⟩,⟨⟨(R Z347 u72 72),Z3859,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z5040 u126 126),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R Z1920 u103 103),Z7539,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u49 Z2591 49)⟩,⟨⟨Z561,Z4080,Z561,Z561⟩,⟨Z1393,Z5510,Z1393,Z1393⟩,⟨(R u109 Z2122 109),(R (R Z7677 u52 52) u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4744 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1502 29),Z6821,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2249,Z7800,Z2249,Z2249⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z942,(R (R (R Z4788 u8 8) u72 72) u84 84),Z942,Z942⟩,⟨(R u93 Z1582 93),Z6853,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2283,(R (R Z7836 u52 52) u64 64),Z2283,Z2283⟩⟩,⟨⟨Z165,Z3680,Z165,Z165⟩,⟨Z1147,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1147,Z1147⟩,⟨Z1819,(R Z7314 u52 52),Z1819,Z1819⟩,(R Z2487 u80 80)⟩,⟨⟨(R Z482 u14 14),(R (R Z3982 u8 8) u72 72),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1316,(R Z5245 u126 126),Z1316,Z1316⟩,⟨Z1966,Z7573,Z1966,Z1966⟩,(R u113 Z2713 113)⟩,⟨⟨(R u16 Z584 16),Z4343,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1419,Z5732,Z1419,Z1419⟩,⟨Z2182,(R Z7712 u52 52),Z2182,Z2182⟩,(R u127 Z3043 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3536,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z994,(R (R Z4808 u8 8) u72 72),Z994,Z994⟩,⟨(R Z1655 u80 80),Z6948,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u109 Z2314 109)⟩,⟨⟨(R u65 Z232 65),Z3722,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1182,(R Z4946 u84 84),Z1182,Z1182⟩,⟨Z1850,Z7390,Z1850,Z1850⟩,(R u113 Z2515 113)⟩,⟨⟨Z512,(R (R Z4007 u8 8) u72 72),Z512,Z512⟩,⟨Z1344,(R Z5317 u84 84),Z1344,Z1344⟩,⟨Z1998,(R Z7618 u52 52),Z1998,Z1998⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨(R Z617 u80 80),Z4555,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1442,Z6737,Z1442,Z1442⟩,⟨Z2213,Z7736,Z2213,Z2213⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3579,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1083 93),(R (R Z4831 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1734,Z7095,Z1734,Z1734⟩,(R u109 Z2360 109)⟩,⟨⟨(R Z296 u72 72),Z3767,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1203,Z4997,Z1203,Z1203⟩,⟨Z1866,Z7509,Z1866,Z1866⟩,(R u113 Z2553 113)⟩,⟨⟨Z546,(R (R Z4029 u8 8) u72 72),Z546,Z546⟩,⟨Z1368,Z5418,Z1368,Z1368⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z7654 u52 52),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R (R u56 (R Z2862 u52 52) 56) u64 64)⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z4687 u126 126),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u29 Z1477 29),Z6801,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2236,Z7771,Z2236,Z2236⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3637,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1125,(R (R Z4853 u8 8) u72 72),Z1125,Z1125⟩,⟨Z1765,Z7207,Z1765,Z1765⟩,Z2435⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3863,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R Z5198 u84 84),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z1937,Z7543,Z1937,Z1937⟩,(R u113 Z2605 113)⟩,⟨⟨Z565,Z4095,Z565,Z565⟩,⟨Z1400,Z5587,Z1400,Z1400⟩,⟨Z2150,Z7688,Z2150,Z2150⟩,(R u60 Z2959 60)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4768 u8 8) u72 72) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1509 29),Z6825,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u60 Z2254 60),(R Z7806 u52 52),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z960,(R (R (R Z4793 u8 8) u72 72) u84 84),Z960,Z960⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z6863 u52 52),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R Z2292 u124 124),(R Z7847 u64 64),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z182,Z3689,Z182,Z182⟩,⟨Z1158,(R (R (R Z4887 u8 8) u72 72) u126 126),Z1158,Z1158⟩,⟨Z1825,Z7341,Z1825,Z1825⟩,(R u49 Z2497 49)⟩,⟨⟨Z489,(R (R (R Z3988 u8 8) u72 72) u84 84),Z489,Z489⟩,⟨Z1327,Z5262,Z1327,Z1327⟩,⟨Z1971,Z7580,Z1971,Z1971⟩,(R Z2731 u125 125)⟩,⟨⟨Z595,Z4426,Z595,Z595⟩,⟨(R u60 Z1423 60),(R Z5809 u126 126),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2186,(R Z7718 u52 52),Z2186,Z2186⟩,(R u60 Z3056 60)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3546,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1001,(R (R Z4815 u8 8) u72 72),Z1001,Z1001⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6976 u52 52),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u109 Z2322 109)⟩,⟨⟨Z247,Z3733,Z247,Z247⟩,⟨Z1187,Z4957,Z1187,Z1187⟩,⟨Z1854,Z7493,Z1854,Z1854⟩,(R u113 Z2519 113)⟩,⟨⟨Z525,(R (R Z4011 u8 8) u72 72),Z525,Z525⟩,⟨Z1348,(R (R Z5338 u84 84) u126 126),Z1348,Z1348⟩,⟨Z2003,(R Z7631 u64 64),Z2003,Z2003⟩,Z2787⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4564,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R (R Z1461 u84 84) u124 124),Z6757,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2219,Z7743,Z2219,Z2219⟩,(R u127 Z3246 127)⟩⟩,⟨⟨⟨Z88,Z3594,Z88,Z88⟩,⟨Z1101,(R (R Z4838 u8 8) u72 72),Z1101,Z1101⟩,⟨Z1749,Z7115,Z1749,Z1749⟩,(R u45 Z2383 45)⟩,⟨⟨Z316,Z3826,Z316,Z316⟩,⟨(R u56 Z1210 56),(R Z5010 u126 126),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1870,Z7515,Z1870,Z1870⟩,(R u113 Z2557 113)⟩,⟨⟨Z551,(R (R (R Z4043 u8 8) u72 72) u126 126),Z551,Z551⟩,⟨Z1383,(R Z5441 u126 126),Z1383,Z1383⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z7661 u52 52),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z2893⟩,⟨⟨(R u16 Z787 16),(R (R Z4736 u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1485 93),Z6810,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2240,Z7779,Z2240,Z2240⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3644,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1133,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1133,Z1133⟩,⟨Z1788,Z7243,Z1788,Z1788⟩,Z2466⟩,⟨⟨(R u1 Z421 1),Z3873,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1261 29),Z5213,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1946,Z7549,Z1946,Z1946⟩,(R u113 Z2615 113)⟩,⟨⟨Z569,Z4195,Z569,Z569⟩,⟨Z1404,(R Z5600 u103 103),Z1404,Z1404⟩,⟨Z2157,Z7692,Z2157,Z2157⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z898,(R (R Z4772 u8 8) u72 72),Z898,Z898⟩,⟨(R u93 Z1531 93),Z6832,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u60 Z2259 60),(R Z7811 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3503,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z983 u84 84),(R (R Z4800 u8 8) u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1606,(R Z6870 u52 52),Z1606,Z1606⟩,(R u45 Z2298 45)⟩,⟨⟨(R Z191 u84 84),Z3708,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1172,(R Z4921 u84 84),Z1172,Z1172⟩,⟨Z1833,Z7350,Z1833,Z1833⟩,(R u113 Z2507 113)⟩,⟨⟨(R u78 Z497 78),(R (R Z3994 u8 8) u72 72),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1331,(R Z5285 u103 103),Z1331,Z1331⟩,⟨Z1975,Z7584,Z1975,Z1975⟩,(R u56 Z2746 56)⟩,⟨⟨Z605,Z4451,Z605,Z605⟩,⟨Z1427,Z6481,Z1427,Z1427⟩,⟨Z2197,(R (R Z7722 u52 52) u64 64),Z2197,Z2197⟩,(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3566,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1042,(R (R Z4820 u8 8) u72 72),Z1042,Z1042⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6987,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u45 Z2331 45)⟩,⟨⟨(R Z270 u8 8),Z3739,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1195,Z4980,Z1195,Z1195⟩,⟨Z1858,Z7501,Z1858,Z1858⟩,(R u49 Z2528 49)⟩,⟨⟨Z536,(R (R Z4016 u8 8) u72 72),Z536,Z536⟩,⟨Z1353,(R (R Z5350 u84 84) u126 126),Z1353,Z1353⟩,⟨(R u56 Z2033 56),Z7636,(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R u127 Z2828 127)⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4592 u103 103),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R (R Z1465 u84 84) u124 124),Z6772,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2224,Z7751,Z2224,Z2224⟩,(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1114,(R (R Z4842 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1753,(R Z7139 u52 52),Z1753,Z1753⟩,(R u45 Z2395 45)⟩,⟨⟨(R Z323 u8 8),Z3830,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u56 Z1219 56),(R Z5031 u103 103),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u45 Z1880 45),Z7523,(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u49 Z2587 49)⟩,⟨⟨Z557,Z4063,Z557,Z557⟩,⟨Z1389,Z5476,Z1389,Z1389⟩,⟨(R u45 Z2089 45),Z7671,(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R (R Z4740 u8 8) u72 72),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u93 Z1493 93),Z6814,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2245 60),(R (R Z7786 u52 52) u64 64),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3335⟩⟩,⟨⟨⟨Z139,Z3651,Z139,Z139⟩,⟨Z1137,(R (R (R Z4866 u8 8) u72 72) u126 126),Z1137,Z1137⟩,⟨Z1801,(R Z7266 u52 52),Z1801,Z1801⟩,Z2473⟩,⟨⟨(R u65 Z446 65),Z3877,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1287 93),Z5226,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1953,Z7558,Z1953,Z1953⟩,(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,⟨⟨Z574,Z4227,Z574,Z574⟩,⟨Z1409,Z5633,Z1409,Z1409⟩,⟨Z2166,(R Z7699 u52 52),Z2166,Z2166⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z908,(R (R (R Z4776 u8 8) u72 72) u103 103),Z908,Z908⟩,⟨(R u29 Z1554 29),Z6836,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2269,(R Z7820 u52 52),Z2269,Z2269⟩,Z3413⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28880 ok28880)
