import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s37750 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277079) (lf 9076734934150581715000) (lf 57349)) (node (lf 101715094446217) (lf 1008918473160097859) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825639465) (lf 8264952079822667284510) (lf 3825639465) (lf 3825639465)) (node (lf 123709622509721) (lf 8707610875103090622472) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 13356032135) (lf 3342663) (lf 13356032135) (lf 13356032135)) (node (lf 30239724199943) (lf 95667175669776) (lf 30239724199943) (lf 30239724199943)) (node (lf 12819292319) (lf 7084333445201925619756) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 7305649321597894688782) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 25839664226311) (lf 79169669324816) (lf 25839664226311) (lf 25839664226311)) (node (lf 8707655931444491223180) (lf 7895981166252251250712) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57730333745221) (lf 100067638165556) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638249700) (lf 127554489745446) (lf 15638249700) (lf 15638249700))) (node (node (lf 99516339658901) (lf 112155286634531) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702322573477) (lf 6715398554930970476572) (lf 134702322573477) (lf 134702322573477)) (node (lf 1990867) (lf 1441947) (lf 1990867) (lf 1990867)) (node (lf 7986913385) (lf 17181818990) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1204363) (lf 3309861) (lf 7969885260326791331908) (lf 1204363)) (node (lf 1269899) (lf 7084234350616960499728) (lf 1269899) (lf 1269899)) (node (lf 499763) (lf 112160789856286) (lf 499763) (lf 499763)) (node (lf 1728667) (lf 8560172030501967134728) (lf 1728667) (lf 1728667))) (node (node (lf 684626317392527492) (lf 3391835) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 22542605918217) (lf 105562780467216) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197728441) (lf 100067101294636) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047258181) (lf 118757188632596) (lf 7047258181) (lf 7047258181))) (node (node (lf 783713206245908614) (lf 783715955561054232) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 131403519221927) (lf 7084369463003828371480) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928820162629) (lf 123157382692916) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315497005) (lf 107764488110136) (lf 7315497005) (lf 7315497005))) (node (node (lf 47832446984211) (lf 963864889196724268) (lf 47832446984211) (lf 47832446984211)) (node (lf 1499191) (lf 100066027552796) (lf 1499191) (lf 1499191)) (node (lf 14832672917) (lf 828753601303609382) (lf 14832672917) (lf 14832672917)) (node (lf 208914994790460) (lf 7305793448880598712356) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 4630814725) (lf 3408175) (lf 1153051260938453072) (lf 4630814725)) (node (lf 105014031999119) (lf 8264843985735028801552) (lf 105014031999119) (lf 105014031999119)) (node (lf 1400987) (lf 918829986595848232) (lf 1400987) (lf 1400987)) (node (lf 1826911) (lf 91268860657676) (lf 1826911) (lf 1826911))) (node (node (lf 15944059559947) (lf 3375473) (lf 15944059559947) (lf 15944059559947)) (node (lf 11745468587) (lf 7526974227183351070744) (lf 11745468587) (lf 11745468587)) (node (lf 1728707) (lf 8265105209906579554348) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 108861718052886) (lf 16443547813) (lf 16443547813))) (node (node (lf 114908697059465) (lf 1008913529116033048) (lf 114908697059465) (lf 114908697059465)) (node (lf 106114751766673) (lf 117657945423896) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912724033677) (lf 12885491776) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449944145) (lf 134153572876356) (lf 7449944145) (lf 7449944145))) (node (node (lf 100615985488019) (lf 98960878764067) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091751) (lf 8265105201110486532124) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151126) (lf 78074452492296) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162371) (lf 8707908129171172032550) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3440961) (lf 4764803079) (lf 4764803079)) (node (lf 29140078370853) (lf 79169669365776) (lf 29140078370853) (lf 29140078370853)) (node (lf 12685058221) (lf 918839882200645672) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457315920) (lf 6051207674188580175886) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 95118293082253) (lf 3416479) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292621) (lf 783709901133512728) (lf 97318390292621) (lf 97318390292621)) (node (lf 126457193447558) (lf 105564793733166) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040911047) (lf 107763145932836) (lf 16040911047) (lf 16040911047))) (node (node (lf 7748434236364146507923) (lf 864780749256523806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8929043885775664726162) (lf 810733698323644444) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395921) (lf 738675560167014408) (lf 53331750395921) (lf 53331750395921)) (node (lf 958579) (lf 17181573200) (lf 958579) (lf 958579))) (node (node (lf 48929945346057) (lf 12885426211) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653868811560468630) (lf 7527046288075924013086) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076770979996205891734) (lf 127552476479496) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326217) (lf 1107999869354557520) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548871) (lf 3375389) (lf 9002983986652628320312) (lf 548871)) (node (lf 828746454143238280) (lf 14362001475) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362543129) (lf 100066161770526) (lf 4362543129) (lf 4362543129)) (node (lf 761939) (lf 891809492369981448) (lf 761939) (lf 761939))) (node (node (lf 40133315338247) (lf 3375437) (lf 40133315338247) (lf 40133315338247)) (node (lf 88859811084653856798556166) (lf 7084360451406527102992) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564831) (lf 7895990184446622285868) (lf 1564831) (lf 1564831)) (node (lf 1876163) (lf 1044931880103510030) (lf 1876163) (lf 1876163))) (node (node (lf 9961448974183116652550) (lf 10939924496) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1433647) (lf 7084333434206809341976) (lf 1433647) (lf 1433647)) (node (lf 48933703852041) (lf 7527136372163099492404) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726091) (lf 17181229094) (lf 15906726091) (lf 15906726091))) (node (node (lf 12147957909) (lf 123158389325864) (lf 12147957909) (lf 12147957909)) (node (lf 134702859493557) (lf 95667980976156) (lf 134702859493557) (lf 134702859493557)) (node (lf 14564352197) (lf 13959913552) (lf 14564352197) (lf 14564352197)) (node (lf 7986815033) (lf 792724804888477732) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1597587) (lf 3227943) (lf 8707800059272789360708) (lf 1597587)) (node (lf 10478164998020038606860) (lf 7895891089861657165840) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516123) (lf 123155906297886) (lf 516123) (lf 516123)) (node (lf 6510321741) (lf 8560181037701221892104) (lf 6510321741) (lf 6510321741))) (node (node (lf 83572548509830) (lf 3375457) (lf 83572548509830) (lf 83572548509830)) (node (lf 57727112241161) (lf 1008885487811231760) (lf 57727112241161) (lf 57727112241161)) (node (lf 9445602264933595545776) (lf 105564659515436) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7315693605) (lf 17181081620) (lf 7315693605) (lf 7315693605))) (node (node (lf 44531361898509) (lf 864780748853870616) (lf 44531361898509) (lf 44531361898509)) (node (lf 131403384971431) (lf 8264961083723387158552) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114947140) (lf 105565330604086) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307833233580) (lf 127555697705016) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 47832446984199) (lf 819750800632234030) (lf 47832446984199) (lf 47832446984199)) (node (lf 65424767508503) (lf 7527136358968959959068) (lf 65424767508503) (lf 65424767508503)) (node (lf 990910679371776148) (lf 891820488761327684) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 17249001711) (lf 8560181053094384680996) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 13221568645) (lf 3424565) (lf 9076843038133824847960) (lf 13221568645)) (node (lf 999903581552459926) (lf 6641539514444890226704) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575917) (lf 864790088797028392) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 114358605185036) (lf 15101321431) (lf 15101321431))) (node (node (lf 42334217707533) (lf 3482023) (lf 42334217707533) (lf 42334217707533)) (node (lf 15772016811) (lf 711652306692849688) (lf 15772016811) (lf 15772016811)) (node (lf 11953940561512599404548) (lf 7527082325669036064814) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449944167) (lf 130851950936086) (lf 7449944167) (lf 7449944167))) (node (node (lf 114910844559501) (lf 107212853280796) (lf 114910844559501) (lf 114910844559501)) (node (lf 864788446912544912) (lf 6346391615862070296604) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121509793800333) (lf 117660629778496) (lf 121509793800333) (lf 121509793800333)) (node (lf 202317522370640) (lf 118760544075846) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 118209782210711) (lf 963869287243235380) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669463) (lf 819741997224230942) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415315) (lf 82472499068936) (lf 135804250415315) (lf 135804250415315)) (node (lf 3293443) (lf 972878686393663544) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617434119) (lf 3547567) (lf 2617434119) (lf 2617434119)) (node (lf 88255274414894044026257412) (lf 6420241635954756255760) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564735) (lf 112155286896680) (lf 1564735) (lf 1564735)) (node (lf 141302345490641) (lf 107761669537806) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 112710479093893) (lf 3539325) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739125901) (lf 83567715876888) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933166964805) (lf 11677532206) (lf 48933166964805) (lf 48933166964805)) (node (lf 15503777959) (lf 127554355527716) (lf 15503777959) (lf 15503777959))) (node (node (lf 15944596496389) (lf 918821190502998046) (lf 15944596496389) (lf 15944596496389)) (node (lf 64324987412501) (lf 918820090991149084) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436416017) (lf 972862740790706184) (lf 5436416017) (lf 5436416017)) (node (lf 7852564533) (lf 134154915053656) (lf 7852564533) (lf 7852564533))) (node (node (lf 48932092846101) (lf 1008911876090257472) (lf 48932092846101) (lf 48932092846101)) (node (lf 31339772813337) (lf 6715398556030482104350) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287348809) (lf 17180983304) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293453) (lf 1071975470382039128) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 8781695115361749106744) (lf 1138821)) (node (lf 972878684850667656) (lf 15033983072) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288719513) (lf 7527136360068471586846) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827037) (lf 140749300629512) (lf 1827037) (lf 1827037))) (node (node (lf 40134926082057) (lf 3178833) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875364007) (lf 8264952072126085890064) (lf 127005875364007) (lf 127005875364007)) (node (lf 1441187619047702584) (lf 810742495758942252) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892547) (lf 82473304375316) (lf 1892547) (lf 1892547))) (node (node (lf 96216999387271) (lf 734172511369134104) (lf 96216999387271) (lf 96216999387271)) (node (lf 11142328842320922066958) (lf 7895990173451506008088) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 99135754527527676485861384) (lf 918833285130944564) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15772246187) (lf 13960085584) (lf 15772246187) (lf 15772246187))) (node (node (lf 12147925125) (lf 819749701120606252) (lf 12147925125) (lf 12147925125)) (node (lf 134702859460773) (lf 7084360458003596869660) (lf 134702859460773) (lf 134702859460773)) (node (lf 14161584277) (lf 15973179502) (lf 14161584277) (lf 14161584277)) (node (lf 7852466233) (lf 1153012775078117412) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 1409359877) (lf 3457321) (lf 7969930297422576746566) (lf 1409359877)) (node (lf 990895282651873428) (lf 6346382602065745772560) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548467) (lf 864785690750451752) (lf 1548467) (lf 1548467)) (node (lf 6241755165) (lf 8707800026287440527368) (lf 6241755165) (lf 6241755165))) (node (node (lf 9597722763) (lf 3490145) (lf 9597722763) (lf 9597722763)) (node (lf 57728185999369) (lf 123154966773776) (lf 57728185999369) (lf 57728185999369)) (node (lf 1153027620096901296) (lf 11543314476) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906709733) (lf 9002839851673342902292) (lf 15906709733) (lf 15906709733))) (node (node (lf 10035389073414974177288) (lf 107212584845336) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8781505959783715651750) (lf 7896071238244798824472) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724082885) (lf 963870381587365942) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 135252279214136) (lf 1957999) (lf 1957999))) (node (node (lf 100615582834835) (lf 11678277678) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730989123407855654) (lf 10469572636) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269854576788) (lf 972886381565771846) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 17248936127) (lf 1153049058962374692) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 11074183301) (lf 3506487) (lf 1153052362329145452) (lf 11074183301)) (node (lf 319523) (lf 7526983229984559317008) (lf 319523) (lf 319523)) (node (lf 4094074909) (lf 963869282075574312) (lf 4094074909) (lf 4094074909)) (node (lf 14967038111) (lf 130851279847436) (lf 14967038111) (lf 14967038111))) (node (node (lf 95117487743115) (lf 3424633) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926403964965) (lf 6715326495137909162008) (lf 59926403964965) (lf 59926403964965)) (node (lf 1630279) (lf 7084369475098456277038) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 9002749780780306956310) (lf 7449927719) (lf 7449927719))) (node (node (lf 936845489248256140) (lf 89620801191966) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 3691421747) (lf 7084261378811794538524) (lf 3691421747) (lf 3691421747)) (node (lf 8117504253868195217548) (lf 14362001480) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577896691) (lf 135253218738246) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026202252887867526) (lf 918834384642531382) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642742935) (lf 10603528222) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415303) (lf 90169080578056) (lf 135804250415303) (lf 135804250415303)) (node (lf 3449251) (lf 972885283463430212) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134560903) (lf 3260741) (lf 10134560903) (lf 10134560903)) (node (lf 810742502000967812) (lf 774698305577123856) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4228309039) (lf 13690830888) (lf 4228309039) (lf 4228309039)) (node (lf 141302345441489) (lf 127552879132686) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 7526974222789667537028) (lf 711647910458277904) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915728511117) (lf 1008889885857480728) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874311) (lf 7896125293534955274286) (lf 57729796874311) (lf 57729796874311)) (node (lf 860261) (lf 135250937036836) (lf 860261) (lf 860261))) (node (node (lf 10182836929063844724740) (lf 1008893184392585246) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 64324987297813) (lf 6420241642551826022428) (lf 64324987297813) (lf 64324987297813)) (node (lf 15034097868) (lf 140747891376140) (lf 15034097868) (lf 15034097868)) (node (lf 2023543) (lf 130857453863016) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028832560988168) (lf 1335368) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362543159) (lf 95668115193886) (lf 4362543159) (lf 4362543159)) (node (lf 5973401625) (lf 7969732104954111623176) (lf 5973401625) (lf 5973401625)) (node (lf 3457297) (lf 140753327489132) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138823) (lf 3473695) (lf 8781713129760258621496) (lf 1138823)) (node (lf 253979) (lf 6346364587667236257808) (lf 253979) (lf 253979)) (node (lf 101717040857240) (lf 918821190503039006) (lf 101717040857240) (lf 101717040857240)) (node (lf 1827027) (lf 1153022668803866632) (lf 1827027) (lf 1827027))) (node (node (lf 79791760605869320014209030) (lf 3424599) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1035923583015338118) (lf 100065222246416) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 106115691389105) (lf 8264952087519248678956) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925283) (lf 11812372500) (lf 1925283) (lf 1925283))) (node (node (lf 6420178585566483398790) (lf 89620398538776) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318524510351) (lf 7527082313574408159256) (lf 97318524510351) (lf 97318524510351)) (node (lf 13758980235) (lf 112162266251316) (lf 13758980235) (lf 13758980235)) (node (lf 893029) (lf 15973351534) (lf 893029) (lf 893029))) (node (node (lf 47830836387863) (lf 918828892922937388) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424759956) (lf 7896017197248293535772) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443449541) (lf 2097307) (lf 16443449541) (lf 16443449541)) (node (lf 1693418338862694456) (lf 140749300858916) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 2483134469) (lf 3391789) (lf 8707908146763358076998) (lf 2483134469)) (node (lf 10551816850382935736334) (lf 7084252365015470014480) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564843) (lf 1008900880973791272) (lf 1564843) (lf 1564843)) (node (lf 15101304989) (lf 8707908112678497615880) (lf 15101304989) (lf 15101304989))) (node (node (lf 13624270987) (lf 3195235) (lf 13624270987) (lf 13624270987)) (node (lf 3154485291) (lf 6420169582758764707864) (lf 3154485291) (lf 3154485291)) (node (lf 680003) (lf 7896125292435443646508) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 90170020102166) (lf 16443613413) (lf 16443613413))) (node (node (lf 79724190736521) (lf 10939990040) (lf 79724190736521) (lf 79724190736521)) (node (lf 8781505959233624260750) (lf 963853888912949272) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 112713566560397) (lf 117659958689846) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 118760409858116) (lf 16040911023) (lf 16040911023))) (node (node (lf 118208171548823) (lf 819754099167117364) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730988573316399126) (lf 7896125283639350624284) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426915254295) (lf 1044953871208480856) (lf 65426915254295) (lf 65426915254295)) (node (lf 140753462083774) (lf 140749300875302) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 1105927) (lf 3473723) (lf 1105927) (lf 1105927)) (node (lf 1368227) (lf 783705503087001616) (lf 1368227) (lf 1368227)) (node (lf 499741) (lf 12214255656) (lf 499741) (lf 499741)) (node (lf 12986944728738600517712) (lf 1062946278478807052) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112711552835723) (lf 3187075) (lf 112711552835723) (lf 112711552835723)) (node (lf 11068532857727317475340) (lf 86871619387416) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12027736550504384708614) (lf 7896026214343152943150) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577798375) (lf 8560181045397803286550) (lf 16577798375) (lf 16577798375))) (node (node (lf 10134659219) (lf 810737553727979550) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 7895918118056491204636) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 123158993305676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577880243) (lf 129756331606096) (lf 16577880243) (lf 16577880243))) (node (node (lf 13745439023113) (lf 105557948629027) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925158) (lf 6641602572536254922782) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 107761266884616) (lf 135804116066455) (lf 135804116066455)) (node (lf 3383707) (lf 1044949474571255888) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208351879) (lf 3211591) (lf 11208351879) (lf 11208351879)) (node (lf 8412526040113556504708) (lf 6641611572038928285712) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575599) (lf 15033172008) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564909264) (lf 17181032462) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 7527046286980976582788) (lf 819734300642795536) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 130303739076749) (lf 7084324427007554584600) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259986953) (lf 8265105211006091182126) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047028777) (lf 107763280150566) (lf 7047028777) (lf 7047028777))) (node (node (lf 99516339626131) (lf 100066497314856) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740197) (lf 7527046286976412385308) (lf 101716973740197) (lf 101716973740197)) (node (lf 15034097808) (lf 10403102742) (lf 15034097808) (lf 15034097808)) (node (lf 16577781975) (lf 130857722298476) (lf 16577781975) (lf 16577781975))) (node (node (lf 119307280507029) (lf 13690830915) (lf 119307280507029) (lf 119307280507029)) (node (lf 35737953542185) (lf 810734799177547806) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973286937) (lf 792724803009429512) (lf 5973286937) (lf 5973286937)) (node (lf 3227925) (lf 7969930289725995352120) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 155653) (lf 3293463) (lf 1153035866164822072) (lf 155653)) (node (lf 119307280490633) (lf 1008918479804039244) (lf 119307280490633) (lf 119307280490633)) (node (lf 3825639449) (lf 7084369466302363254814) (lf 3825639449) (lf 3825639449)) (node (lf 15101272217) (lf 1153012773199069192) (lf 15101272217) (lf 15101272217))) (node (node (lf 1122313) (lf 3457353) (lf 1122313) (lf 1122313)) (node (lf 56628540203047) (lf 7895990169053459496976) (lf 56628540203047) (lf 56628540203047)) (node (lf 1564855) (lf 783720897994670124) (lf 1564855) (lf 1564855)) (node (lf 1892581) (lf 8560027918612425900046) (lf 1892581) (lf 1892581))) (node (node (lf 25840603766799) (lf 918823943845543952) (lf 25840603766799) (lf 25840603766799)) (node (lf 8707709976289488486540) (lf 8264916047727113371672) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933166948361) (lf 7896026217641687826484) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908966) (lf 129753513033766) (lf 1908966) (lf 1908966))) (node (node (lf 10537345173) (lf 112161125400616) (lf 10537345173) (lf 10537345173)) (node (lf 134702322573461) (lf 7084333436405832597532) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728659) (lf 12349300792) (lf 1728659) (lf 1728659)) (node (lf 7986913369) (lf 135256305746036) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1335435) (lf 3326245) (lf 8560181070686570725444) (lf 1335435)) (node (lf 1286173) (lf 684626313029550096) (lf 1286173) (lf 1286173)) (node (lf 499755) (lf 7896125284738862252062) (lf 499755) (lf 499755)) (node (lf 1663131) (lf 8707745983091911983112) (lf 1663131) (lf 1663131))) (node (node (lf 684626317392527492) (lf 3490139) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 57727112241189) (lf 8265006115321614434320) (lf 57727112241189) (lf 57727112241189)) (node (lf 141300197728433) (lf 8264961094718503436332) (lf 141300197728433) (lf 141300197728433)) (node (lf 7047258149) (lf 127553281785876) (lf 7047258149) (lf 7047258149))) (node (node (lf 783713206178758790) (lf 810737553325326360) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131404458762415) (lf 819738699897421848) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535388872717) (lf 8265105214304626065460) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 108863999754296) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 30238650327047) (lf 963864884029186092) (lf 30238650327047) (lf 30238650327047)) (node (lf 31339772796967) (lf 7896026204447548293148) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443482261) (lf 1044926383417786406) (lf 16443482261) (lf 16443482261)) (node (lf 208914994659388) (lf 7969876235535350530084) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 9463472261) (lf 3457327) (lf 1153055658985029712) (lf 9463472261)) (node (lf 122606218043535) (lf 711647908646338576) (lf 122606218043535) (lf 122606218043535)) (node (lf 855787295240175770) (lf 11677319208) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510338135) (lf 11812306956) (lf 6510338135) (lf 6510338135))) (node (node (lf 15944059559941) (lf 3408241) (lf 15944059559941) (lf 15944059559941)) (node (lf 11611234443) (lf 85772107743256) (lf 11611234443) (lf 11611234443)) (node (lf 1613893) (lf 6715425586424339398702) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 114359276273686) (lf 15369543845) (lf 15369543845))) (node (node (lf 114910844559503) (lf 89620666974236) (lf 114910844559503) (lf 114910844559503)) (node (lf 864788446912544912) (lf 123155503644696) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130306960662733) (lf 963875879145504832) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315726417) (lf 135253084520516) (lf 7315726417) (lf 7315726417))) (node (node (lf 118208171532435) (lf 918833285130903604) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802505339063) (lf 774706000279437342) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511405016791359471638) (lf 81372987424776) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3187075) (lf 1153049059096592422) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543626759) (lf 3473729) (lf 1543626759) (lf 1543626759)) (node (lf 29140078338053) (lf 918813493921382416) (lf 29140078338053) (lf 29140078338053)) (node (lf 12685058205) (lf 12885426216) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401323098192) (lf 90169483231246) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 112710479126669) (lf 3441021) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304007577771) (lf 810731499300388888) (lf 130304007577771) (lf 130304007577771)) (node (lf 1035945575395639430) (lf 7896071250339426730030) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 108862657576996) (lf 16040911015) (lf 16040911015))) (node (node (lf 1220629) (lf 864777994370547742) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 819740897712603164) (lf 1482805) (lf 1482805)) (node (lf 5436448785) (lf 747682759421771784) (lf 5436448785) (lf 5436448785)) (node (lf 7852679221) (lf 127557845188696) (lf 7852679221) (lf 7852679221))) (node (node (lf 48932092846103) (lf 12886237248) (lf 48932092846103) (lf 48932092846103)) (node (lf 1515577) (lf 94568603549726) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 129751499767816) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178765) (lf 140751448440912) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 155659) (lf 3391773) (lf 9076770962947600744504) (lf 155659)) (node (lf 972861642219094152) (lf 15033172003) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3825541145) (lf 7896026205547059920926) (lf 3825541145) (lf 3825541145)) (node (lf 761883) (lf 936845488643768328) (lf 761883) (lf 761883))) (node (node (lf 22541666230281) (lf 3391821) (lf 22541666230281) (lf 22541666230281)) (node (lf 88859811120682653817520134) (lf 810727102596153360) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1581121) (lf 8264925065921484406828) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 1062946278613024782) (lf 1876131) (lf 1876131))) (node (node (lf 87420906365067) (lf 9664225296) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026049777679) (lf 783709902878392344) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874249) (lf 105565196386356) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726059) (lf 12349472824) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516339626117) (lf 783720896249823267) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973625493) (lf 7895990175650529263644) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443449555) (lf 14496784472) (lf 16443449555) (lf 16443449555)) (node (lf 7986683961) (lf 6789149506826970382372) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 8560262135479863541828) (lf 7158066364012550996100)) (node (lf 103914386137229) (lf 8264825971336519286800) (lf 103914386137229) (lf 103914386137229)) (node (lf 417835) (lf 8265105202209998159902) (lf 417835) (lf 417835)) (node (lf 794717) (lf 1153030365385375752) (lf 794717) (lf 794717))) (node (node (lf 83572548509828) (lf 3408225) (lf 83572548509828) (lf 83572548509828)) (node (lf 31338833158153) (lf 112159850332176) (lf 31338833158153) (lf 31338833158153)) (node (lf 1153027620231151800) (lf 7896071249239915102252) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564549) (lf 7674674278363839266836) (lf 7852564549) (lf 7852564549))) (node (node (lf 44531361898505) (lf 83567715835928) (lf 44531361898505) (lf 44531361898505)) (node (lf 131403384971407) (lf 864774696171208728) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344237589254090412032012) (lf 8265006136212335362102) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1067481769849749676) (lf 129754720993336) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 84023517438318590189256710) (lf 864786796906020910) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 30239992635415) (lf 105563585773596) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269854691476) (lf 936856485035114564) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 17249001695) (lf 8560262117887677497380) (lf 17249001695) (lf 17249001695)))) (node (node (node (lf 10000375941) (lf 3359031) (lf 9076897081329353392216) (lf 10000375941)) (node (lf 999903581552459918) (lf 6715326490739862650896) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362575901) (lf 98960878764072) (lf 4362575901) (lf 4362575901)) (node (lf 1843423) (lf 118756651761676) (lf 1843423) (lf 1843423))) (node (node (lf 42334217805837) (lf 3252619) (lf 42334217805837) (lf 42334217805837)) (node (lf 8633859947400709554314) (lf 6346391613663047041048) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15369609413) (lf 98967723868206) (lf 15369609413) (lf 15369609413)) (node (lf 7047274567) (lf 135249997512726) (lf 7047274567) (lf 7047274567))) (node (node (lf 114910844559497) (lf 10940022812) (lf 114910844559497) (lf 114910844559497)) (node (lf 105564995960976) (lf 6420178592157042720796) (lf 105564995960976) (lf 105564995960976)) (node (lf 130305886822541) (lf 123158187999296) (lf 130305886822541) (lf 130305886822541)) (node (lf 202317522337872) (lf 127556637229126) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 6715326495144419672198) (lf 1008913530995081268) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 100617327796375) (lf 864777994169024542) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748119) (lf 7674521149379438624776) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326211) (lf 1044936280431722552) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764917767) (lf 3178821) (lf 4764917767) (lf 4764917767)) (node (lf 99517413499013) (lf 6641602564839673528336) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592311) (lf 589864) (lf 4362592311) (lf 4362592311)) (node (lf 123709890961617) (lf 108861181181966) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 112711552835717) (lf 3383707) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915728511141) (lf 918817891967893528) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259987013) (lf 963865983540854830) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 129753378816036) (lf 1908841) (lf 1908841))) (node (node (lf 29139004497941) (lf 10940039198) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638464533) (lf 10469310492) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223377) (lf 1044920334828765192) (lf 6510223377) (lf 6510223377)) (node (lf 16443662517) (lf 135254426697816) (lf 16443662517) (lf 16443662517))) (node (node (lf 48932092846089) (lf 1008913531800387648) (lf 48932092846089) (lf 48932092846089)) (node (lf 3825655861) (lf 7084333437505344225310) (lf 3825655861) (lf 3825655861)) (node (lf 6510288983) (lf 6125057697579801018376) (lf 6510288983) (lf 6510288983)) (node (lf 3244303) (lf 140751985311832) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 9003056044246666379320) (lf 1204357)) (node (lf 972878684850651272) (lf 5756068777307456864272) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115288703129) (lf 105563719991326) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810643) (lf 7674674271766769500168) (lf 1810643) (lf 1810643))) (node (node (lf 79791760533807327459983364) (lf 3244369) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338427527) (lf 7084369458605781860368) (lf 127005338427527) (lf 127005338427527)) (node (lf 175926223028284) (lf 7527082324569524437036) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892515) (lf 7674521155976508391444) (lf 1892515) (lf 1892515))) (node (node (lf 96217938927759) (lf 702645109250031640) (lf 96217938927759) (lf 96217938927759)) (node (lf 11142328850567594852366) (lf 8264925054926368129048) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1663051) (lf 12080185396) (lf 1663051) (lf 1663051)) (node (lf 1071986469458493610) (lf 14496956504) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 6641530511650192507012) (lf 864785690750451747) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702322458773) (lf 810733699665920028) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832836805) (lf 16375832692) (lf 14832836805) (lf 14832836805)) (node (lf 7047159865) (lf 828759099465728036) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 2483101701) (lf 3162411) (lf 8560226107782356140102) (lf 2483101701)) (node (lf 990895282651873420) (lf 6420169578360718196752) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548459) (lf 94562832187432) (lf 1548459) (lf 1548459)) (node (lf 761885) (lf 8560262102494514708488) (lf 761885) (lf 761885))) (node (node (lf 11476770955) (lf 3514795) (lf 11476770955) (lf 11476770955)) (node (lf 10920940896786378440712) (lf 5829873772398985314328) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 565315) (lf 963864884029227052) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 9076626827968315326484) (lf 16443580645) (lf 16443580645))) (node (node (lf 1225023080250851340) (lf 918823944382414872) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 8781442908838841073806) (lf 8265006119719660945432) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323595) (lf 1008906378532159542) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449960495) (lf 17181376568) (lf 7449960495) (lf 7449960495))) (node (node (lf 118207768879251) (lf 963865983540641827) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730989123407855638) (lf 963856087936204828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 1044943975603830854) (lf 1761367) (lf 1761367)) (node (lf 140753999085790) (lf 828759099599945766) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 13221666949) (lf 3522871) (lf 1153055660864077932) (lf 13221666949)) (node (lf 352291) (lf 86871082516496) (lf 352291) (lf 352291)) (node (lf 499765) (lf 1008905279020367912) (lf 499765) (lf 499765)) (node (lf 1826975) (lf 134149814779916) (lf 1826975) (lf 1826975))) (node (node (lf 112709673787531) (lf 3449251) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926403915789) (lf 7084261376612771282968) (lf 59926403915789) (lf 59926403915789)) (node (lf 12027664485213765386246) (lf 819750794525327406) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986798631) (lf 9076536757075279380502) (lf 7986798631) (lf 7986798631))) (node (node (lf 936845489248256136) (lf 774708756708950046) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 3691405331) (lf 711654507863588892) (lf 3691405331) (lf 3691405331)) (node (lf 8707800064226900869260) (lf 15033172040) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443662547) (lf 17181491270) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026205551489900678) (lf 12214255651) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802505322663) (lf 963857187447570462) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441649815) (lf 91268592222216) (lf 119311441649815) (lf 119311441649815)) (node (lf 3482023) (lf 1044942877501489220) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208302727) (lf 3293509) (lf 11208302727) (lf 11208302727)) (node (lf 1026919682631049378) (lf 7527046280379342618640) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4228309023) (lf 963882476215304232) (lf 4228309023) (lf 4228309023)) (node (lf 1013431976714764496) (lf 129751902421006) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7527046280383705464964) (lf 89619861667856) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304812916909) (lf 6420241640352802766872) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535120453641) (lf 8265060175009817395246) (lf 44535120453641) (lf 44535120453641)) (node (lf 860233) (lf 17181212708) (lf 860233) (lf 860233))) (node (node (lf 86321931657363) (lf 94568939094056) (lf 86321931657363) (lf 86321931657363)) (node (lf 93089501971846011145191444) (lf 6641602571436743295004) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123159329734800) (lf 10403037198) (lf 123159329734800) (lf 123159329734800)) (node (lf 7986667575) (lf 134155988795496) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330573028832560971784) (lf 589891) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 31339772715033) (lf 7895990176750040891422) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510288969) (lf 8560027915313891016712) (lf 6510288969) (lf 6510288969)) (node (lf 3522833) (lf 140753864360052) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 1153051259327840312) (lf 1204359)) (node (lf 1286299) (lf 6420151563962208682000) (lf 1286299) (lf 1286299)) (node (lf 105565532897432) (lf 10603790366) (lf 105565532897432) (lf 105565532897432)) (node (lf 1827019) (lf 7305793433487435923464) (lf 1827019) (lf 1827019))) (node (node (lf 79791760605869320014209028) (lf 3473751) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1035927981061849222) (lf 8264961079325340647440) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 141300197744825) (lf 7084369473998944649260) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990851) (lf 101165002326036) (lf 1990851) (lf 1990851))) (node (node (lf 711647915559436422) (lf 774708756306296856) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 131403519221931) (lf 98966247473176) (lf 131403519221931) (lf 131403519221931)) (node (lf 15772246155) (lf 7896125296833490157620) (lf 15772246155) (lf 15772246155)) (node (lf 893005) (lf 16376004724) (lf 893005) (lf 893005))) (node (node (lf 47832447000599) (lf 11543085091) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002839869819446395028) (lf 8264952078723155656732) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564237461) (lf 747687708499165220) (lf 14564237461) (lf 14564237461)) (node (lf 1693418338057388088) (lf 8560118002699601379364) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 4630618117) (lf 3457325) (lf 8560262142076933308496) (lf 4630618117)) (node (lf 10551960965571011592206) (lf 702640711539064848) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564827) (lf 819750793317302312) (lf 1564827) (lf 1564827)) (node (lf 1810637) (lf 1153049057083326472) (lf 1810637) (lf 1810637))) (node (node (lf 13624500363) (lf 3309923) (lf 13624500363) (lf 13624500363)) (node (lf 3020251147) (lf 6641530511643681980440) (lf 3020251147) (lf 3020251147)) (node (lf 1614019) (lf 8265060173910305767468) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 91269531746326) (lf 15906676933) (lf 15906676933))) (node (node (lf 97316511015053) (lf 10201096216) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751783085) (lf 112160387203096) (lf 106114751783085) (lf 106114751783085)) (node (lf 130305886871693) (lf 123157516910646) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407344877742) (lf 127556503011396) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 100615582834823) (lf 819754092724666420) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107957927) (lf 8265060165114212745244) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426780905495) (lf 140753058463771) (lf 65426780905495) (lf 65426780905495)) (node (lf 135255903944894) (lf 8560118003799113007142) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 1006706695) (lf 1006706695)) (node (lf 1400995) (lf 810727101253877776) (lf 1400995) (lf 1400995)) (node (lf 12953559221) (lf 963870381587218472) (lf 12953559221) (lf 12953559221)) (node (lf 12986944728738600517712) (lf 140749300662284) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 86321394720901) (lf 3219847) (lf 86321394720901) (lf 86321394720901)) (node (lf 11068532865973856059404) (lf 7895918115857467949080) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 127008023044231) (lf 8264961095818015064110) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257863) (lf 91270471270436) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013707411) (lf 810734798842003486) (lf 12013707411) (lf 12013707411)) (node (lf 16308936883) (lf 8264852999531353325596) (lf 16308936883) (lf 16308936883)) (node (lf 1712209) (lf 8265105227498765598796) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 130855843250256) (lf 16309182643) (lf 16309182643))) (node (node (lf 31337759301653) (lf 918839882200645667) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653869361651925142) (lf 6715389548831227346974) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571270) (lf 108860778528776) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178761) (lf 1062963873080770640) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355835527) (lf 3227975) (lf 13355835527) (lf 13355835527)) (node (lf 1368103) (lf 6715398548333900709904) (lf 1368103) (lf 1368103)) (node (lf 12953575583) (lf 1008923970718318632) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214430691536) (lf 6125057700878335901710) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 1171471) (lf 819744752043212816) (lf 1171471) (lf 1171471)) (node (lf 130304812884109) (lf 774702703623634968) (lf 130304812884109) (lf 130304812884109)) (node (lf 48933703852101) (lf 7084369478396991160372) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638249700) (lf 108862791794726) (lf 15638249700) (lf 15638249700))) (node (node (lf 10537312403) (lf 105564055535656) (lf 10537312403) (lf 10537312403)) (node (lf 101716973740181) (lf 94568469331996) (lf 101716973740181) (lf 101716973740181)) (node (lf 123159329734800) (lf 11007123492) (lf 123159329734800) (lf 123159329734800)) (node (lf 16577781943) (lf 135255768875116) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094462601) (lf 963882476215304227) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953542169) (lf 7527082316872943042590) (lf 35737953542169) (lf 35737953542169)) (node (lf 12691792317210438467608) (lf 6789149491433807593480) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3277077) (lf 8560226100085774745656) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90119) (lf 3375385) (lf 8560262128882793775160) (lf 90119)) (node (lf 119309428007061) (lf 14362001443) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737953443865) (lf 819741998432305182) (lf 35737953443865) (lf 35737953443865)) (node (lf 123159866687640) (lf 828759097586679816) (lf 123159866687640) (lf 123159866687640))) (node (node (lf 13745036271623) (lf 3539273) (lf 13745036271623) (lf 13745036271623)) (node (lf 56628003266567) (lf 8264925050528321617936) (lf 56628003266567) (lf 56628003266567)) (node (lf 12819226783) (lf 7527055302971760164908) (lf 12819226783) (lf 12819226783)) (node (lf 1925349) (lf 882802293517877262) (lf 1925349) (lf 1925349))) (node (node (lf 25840603750411) (lf 918813493921603600) (lf 25840603750411) (lf 25840603750411)) (node (lf 8707709974640019669132) (lf 6641611576436974796824) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259970569) (lf 8264961099116549947444) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908964) (lf 130853024677926) (lf 1908964) (lf 1908964))) (node (node (lf 99516071190661) (lf 1335336) (lf 99516071190661) (lf 99516071190661)) (node (lf 103916265447589) (lf 783712101901647900) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309215443) (lf 13154607172) (lf 16309215443) (lf 16309215443)) (node (lf 7986913337) (lf 17181868148) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1597579) (lf 3162407) (lf 7969930296323065118788) (lf 1597579)) (node (lf 10478164980977407000588) (lf 7526956208386795044880) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516147) (lf 8265060166213724373022) (lf 516147) (lf 516147)) (node (lf 999920077649821850) (lf 7674737322161552801800) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 79174032212100) (lf 3539291) (lf 79174032212100) (lf 79174032212100)) (node (lf 31338833174537) (lf 918813493921644560) (lf 31338833174537) (lf 31338833174537)) (node (lf 141300197695665) (lf 864785691287486508) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852630117) (lf 129752305074196) (lf 7852630117) (lf 7852630117))) (node (node (lf 1187857) (lf 810731500307120152) (lf 1187857) (lf 1187857)) (node (lf 131403519221903) (lf 7527091320773662916632) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928820162573) (lf 864791188845625398) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307497500845) (lf 114361557975096) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47830836371463) (lf 1008900880973979692) (lf 47830836371463) (lf 47830836371463)) (node (lf 31339772698647) (lf 8264961085922410414108) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443285653) (lf 936849887965347896) (lf 16443285653) (lf 16443285653)) (node (lf 208914457788476) (lf 8560172045895129923620) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 10000343173) (lf 3277107) (lf 8707908156658962727000) (lf 10000343173)) (node (lf 855771350710796430) (lf 6346391609265000529936) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548349) (lf 963865983540641832) (lf 1548349) (lf 1548349)) (node (lf 6510338079) (lf 101164465455116) (lf 6510338079) (lf 6510338079))) (node (node (lf 24740957921293) (lf 3441009) (lf 24740957921293) (lf 24740957921293)) (node (lf 15772000427) (lf 7895909108658213191704) (lf 15772000427) (lf 15772000427)) (node (lf 97926681079912863791333380) (lf 7084360467899201519662) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041038983332) (lf 118757322850326) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 97316510998665) (lf 783715955829489692) (lf 97316510998665) (lf 97316510998665)) (node (lf 105564995961004) (lf 8265105198911463276568) (lf 105564995961004) (lf 105564995961004)) (node (lf 130306155323533) (lf 112163071557696) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657385143260479568) (lf 17181474884) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 100615985488007) (lf 12080021539) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107859607) (lf 783713199668396062) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215052822) (lf 7674512142180183867400) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3227907) (lf 1153051258119880742) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617368583) (lf 3506497) (lf 2617368583) (lf 2617368583)) (node (lf 88255274378863047984037892) (lf 9664004112) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12684992669) (lf 963875879145439272) (lf 12684992669) (lf 12684992669)) (node (lf 123710025179345) (lf 11812323342) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 112711552868493) (lf 3473789) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 819738698689347608) (lf 95119232770189) (lf 95119232770189)) (node (lf 1035945575395639430) (lf 8265006131814288850990) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 114360215797796) (lf 16577781959) (lf 16577781959))) (node (node (lf 15944596496403) (lf 918821190502735902) (lf 15944596496403) (lf 15944596496403)) (node (lf 29140480991253) (lf 864776894657396764) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510223433) (lf 828747552714588168) (lf 6510223433) (lf 6510223433)) (node (lf 958565) (lf 129756868477016) (lf 958565) (lf 958565))) (node (node (lf 31337759285257) (lf 12885450816) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558581) (lf 7895981169550786134046) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798001593970114710) (lf 130851011411976) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195149) (lf 1044953872617767000) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473693) (lf 1153040264211398712) (lf 77978150488493595035746308)) (node (lf 972878684850667668) (lf 15033720928) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288719541) (lf 8264961087021922041886) (lf 106115288719541) (lf 106115288719541)) (node (lf 778315) (lf 972874285662797832) (lf 778315) (lf 778315))) (node (node (lf 40133852274697) (lf 3457357) (lf 40133852274697) (lf 40133852274697)) (node (lf 88859811120685952352403462) (lf 7527082309176361648144) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1441187619047702584) (lf 6715425585324827770924) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925351) (lf 140749300678670) (lf 1925351) (lf 1925351))) (node (node (lf 96216999387275) (lf 1008885487811190800) (lf 96216999387275) (lf 96216999387275)) (node (lf 11142112669538808283150) (lf 7527055291976643887128) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 57730333745161) (lf 7896071253637961613364) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943819) (lf 13154779204) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537312389) (lf 783720904101576748) (lf 10537312389) (lf 10537312389)) (node (lf 134702591025317) (lf 8264925057125391384604) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564352149) (lf 15570526312) (lf 14564352149) (lf 14564352149)) (node (lf 7852597337) (lf 7969741127546529169444) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 1089541) (lf 3326247) (lf 8707836088069808390212) (lf 1089541)) (node (lf 846763051944411276) (lf 5829873768000938803216) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11584834534455200006170) (lf 783720896249823272) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510321693) (lf 7969930263337716285448) (lf 6510321693) (lf 6510321693))) (node (node (lf 1006739467) (lf 3440993) (lf 1006739467) (lf 1006739467)) (node (lf 57728185999397) (lf 8265060158517142978576) (lf 57728185999397) (lf 57728185999397)) (node (lf 1153027620231151792) (lf 8265006130714777223212) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7852564517) (lf 8560117993903508357140) (lf 7852564517) (lf 7852564517))) (node (node (lf 44531361882121) (lf 89620398800920) (lf 44531361882121) (lf 44531361882121)) (node (lf 131403384938639) (lf 7527136356769936703512) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947084) (lf 918834384642572342) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307833036972) (lf 130854232637496) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 84023517546404981246148614) (lf 918829986595848227) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424633159703) (lf 7896071240443822080028) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098997070428668052) (lf 1044942876092203076) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 17249001663) (lf 1153040262869221412) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 11074117765) (lf 3408183) (lf 1153051262549065832) (lf 11074117765)) (node (lf 8191210140077751713934) (lf 7084261372214724771856) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 532541) (lf 918833285130780712) (lf 532541) (lf 532541)) (node (lf 15101321375) (lf 127552744914956) (lf 15101321375) (lf 15101321375))) (node (node (lf 81000834017446539126980612) (lf 3375481) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 6420178589958019465240) (lf 1417261) (lf 1417261)) (node (lf 13758931077) (lf 7896017207143898185774) (lf 13758931077) (lf 13758931077)) (node (lf 7047274535) (lf 17181098006) (lf 7047274535) (lf 7047274535))) (node (node (lf 792713258540826760) (lf 10469531676) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 105564995944592) (lf 6641539521041959993372) (lf 105564995944592) (lf 105564995944592)) (node (lf 130306960629901) (lf 13690830920) (lf 130306960629901) (lf 130306960629901)) (node (lf 202317388120144) (lf 130855172161606) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 7895918115861830975622) (lf 864791194952532022) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968418983) (lf 86866250760222) (lf 135801968418983) (lf 135801968418983)) (node (lf 122610110881991) (lf 8559964864919107715080) (lf 122610110881991) (lf 122610110881991)) (node (lf 3350935) (lf 1098979475960266808) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3195205) (lf 4765048839) (lf 4765048839)) (node (lf 125906229502117) (lf 6715389541134645952528) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592303) (lf 117653516124200) (lf 4362592303) (lf 4362592303)) (node (lf 141302345474265) (lf 114358739402766) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 112711552966797) (lf 734170311808974864) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390243469) (lf 10200875032) (lf 97318390243469) (lf 97318390243469)) (node (lf 40136939708425) (lf 1008901980485648430) (lf 40136939708425) (lf 40136939708425)) (node (lf 860263) (lf 130852890460196) (lf 860263) (lf 860263))) (node (node (lf 29139004465157) (lf 10603749406) (lf 29139004465157) (lf 29139004465157)) (node (lf 64325255864357) (lf 963856087935942684) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396644407632368042000) (lf 140747891343368) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16443547829) (lf 17181638744) (lf 16443547829) (lf 16443547829))) (node (node (lf 10330428896601853558792) (lf 112155286896675) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953558569) (lf 783713201413275678) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287348761) (lf 792723703497785352) (lf 53332287348761) (lf 53332287348761)) (node (lf 3408145) (lf 140753059053672) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335429) (lf 3408159) (lf 9076843020541638803512) (lf 1335429)) (node (lf 1269787) (lf 5829855753602429288464) (lf 1269787) (lf 1269787)) (node (lf 105565532897460) (lf 7896071241543333707806) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810635) (lf 8560117987306438590472) (lf 1810635) (lf 1810635))) (node (node (lf 79791760605864921497911300) (lf 3359063) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 819750800901554310) (lf 819734301850910736) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 175926223028280) (lf 98967589650476) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990891) (lf 1153003977911222292) (lf 1990891) (lf 1990891))) (node (node (lf 96217938911371) (lf 734173610880778264) (lf 96217938911371) (lf 96217938911371)) (node (lf 11142328850567594819598) (lf 7084360455804573614104) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12175328511995280900106) (lf 963869282075738164) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1941613) (lf 15570698344) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 864785697394393132) (lf 1237015) (lf 1237015)) (node (lf 6936804533563976614036) (lf 7527082315773431414812) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443482329) (lf 16509747227) (lf 16443482329) (lf 16443482329)) (node (lf 1693418338862825560) (lf 1044931881579905060) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 4630585349) (lf 3244331) (lf 8707800060372300988486) (lf 4630585349)) (node (lf 8117414155484147122316) (lf 6641530507245635469328) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548443) (lf 918828887084204072) (lf 1548443) (lf 1548443)) (node (lf 1843421) (lf 8707836055084459556872) (lf 1843421) (lf 1843421))) (node (node (lf 13624254603) (lf 3539297) (lf 13624254603) (lf 13624254603)) (node (lf 10920940896786378424328) (lf 702645107438092312) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 581699) (lf 1008900880974020652) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 1153022669609173012) (lf 15638241477) (lf 15638241477))) (node (node (lf 1225023080250851336) (lf 918817891968114712) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 8781505959783715651726) (lf 918817891968155672) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724082829) (lf 112162400469046) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927727) (lf 108864805060676) (lf 7449927727) (lf 7449927727))) (node (node (lf 87421443301511) (lf 1008901984982138926) (lf 87421443301511) (lf 87421443301511)) (node (lf 93696104703966975552176150) (lf 1008892084880998428) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426915254343) (lf 972891879123910736) (lf 65426915254343) (lf 65426915254343)) (node (lf 140753999085758) (lf 936845490657034278) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 13221798021) (lf 3359035) (lf 13221798021) (lf 13221798021)) (node (lf 417827) (lf 8264852992934283558928) (lf 417827) (lf 417827)) (node (lf 4094009373) (lf 864791188308672552) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 135249326424076) (lf 1843297) (lf 1843297))) (node (node (lf 95118293049483) (lf 3506553) (lf 95118293049483) (lf 95118293049483)) (node (lf 11068316684945203691532) (lf 711652308840333336) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12027736542807803314182) (lf 7527091332868290822190) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6912794663) (lf 7674674279463350894614) (lf 6912794663) (lf 6912794663))) (node (node (lf 936845489248239752) (lf 774706001822973982) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 92487031301390908245950482) (lf 7526983236581629083676) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707854109071898132620) (lf 1008923970718318664) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443662515) (lf 118761215164496) (lf 16443662515) (lf 16443662515))) (node (node (lf 7896026205551422750854) (lf 12214362166) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135801968320663) (lf 1008893184392364062) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415255) (lf 11812274184) (lf 135804250415255) (lf 135804250415255)) (node (lf 3514795) (lf 972886382975057990) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355786375) (lf 3342661) (lf 13355786375) (lf 13355786375)) (node (lf 1026915284114751620) (lf 94567664025616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4228243487) (lf 1008918473160097832) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942040) (lf 130851414065166) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 7527046286980976582794) (lf 774698303698001936) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130304007577741) (lf 6641602569237720039448) (lf 130304007577741) (lf 130304007577741)) (node (lf 57730333745223) (lf 117659421818926) (lf 57730333745223) (lf 57730333745223)) (node (lf 860201) (lf 11812519974) (lf 860201) (lf 860201))) (node (node (lf 99516071190675) (lf 95668450738216) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337380) (lf 6715389547731715719196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027423888) (lf 140747891392526) (lf 14027423888) (lf 14027423888)) (node (lf 16577880279) (lf 135255500439656) (lf 16577880279) (lf 16577880279))) (node (node (lf 84122774184073) (lf 1597512) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825655849) (lf 8264925058224903012382) (lf 3825655849) (lf 3825655849)) (node (lf 53332287234073) (lf 8707601867903835865096) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178773) (lf 1153029269094957112) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 9076897063737167347768) (lf 1335431)) (node (lf 1302683) (lf 6641512492847125954576) (lf 1302683) (lf 1302683)) (node (lf 105565532881048) (lf 963857187447832606) (lf 105565532881048) (lf 105565532881048)) (node (lf 1826971) (lf 7674728314962298044424) (lf 1826971) (lf 1826971))) (node (node (lf 84122371432583) (lf 3211609) (lf 84122371432583) (lf 84122371432583)) (node (lf 8486322024707295297670) (lf 864770298124697616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 141300197744817) (lf 819749695013699628) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990819) (lf 107762072190996) (lf 1990819) (lf 1990819))) (node (node (lf 783705509597364358) (lf 774702703288090648) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 105015240155303) (lf 7896017195049270280216) (lf 105015240155303) (lf 105015240155303)) (node (lf 1053954476615417994) (lf 8265060178308352278580) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 892973) (lf 16510222454) (lf 892973) (lf 892973))) (node (node (lf 30238650327059) (lf 11544059948) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857884217955877012) (lf 7084369465202851627036) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443449493) (lf 828752501791981604) (lf 16443449493) (lf 16443449493)) (node (lf 1693417238545760312) (lf 8707691955289546227748) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 2483200005) (lf 3522861) (lf 9076770976141740277840) (lf 2483200005)) (node (lf 10551960982613777399830) (lf 7526974222785304559632) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1466539) (lf 864786790262095912) (lf 1466539) (lf 1466539)) (node (lf 1810589) (lf 78074720927756) (lf 1810589) (lf 1810589))) (node (node (lf 7453250302387237781643) (lf 3342691) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7181033515) (lf 6715317487938654404632) (lf 7181033515) (lf 7181033515)) (node (lf 1630403) (lf 117659287601196) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 11812388886) (lf 15906676901) (lf 15906676901))) (node (node (lf 114908697059469) (lf 963853888912908312) (lf 114908697059469) (lf 114908697059469)) (node (lf 97318524526737) (lf 7896125281440327368728) (lf 97318524526737) (lf 97318524526737)) (node (lf 121510062301381) (lf 8265105215404137693238) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449976937) (lf 129755526299716) (lf 7449976937) (lf 7449976937))) (node (node (lf 118207768879239) (lf 864790088797028387) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107957911) (lf 117658213859356) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151174) (lf 140753058881640) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248821441) (lf 8707691956389057855526) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1543577607) (lf 3375425) (lf 1543577607) (lf 1543577607)) (node (lf 1466531) (lf 819734300642836496) (lf 1466531) (lf 1466531)) (node (lf 12953559213) (lf 1008906378532012072) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348696) (lf 81373390077966) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 95117487743109) (lf 3375485) (lf 95117487743109) (lf 95117487743109)) (node (lf 11068532865973856010252) (lf 8264852997332330070040) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 126458200121538) (lf 864786790799114286) (lf 126458200121538) (lf 126458200121538)) (node (lf 15638257831) (lf 11812503588) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013723795) (lf 819744752982736926) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 774704900767809564) (lf 12282388627) (lf 12282388627)) (node (lf 5436448841) (lf 123159664394326) (lf 5436448841) (lf 5436448841)) (node (lf 1108019665060905138) (lf 134154378182736) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 48929945346069) (lf 918839888039215168) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076626847213796245654) (lf 7084324430306089467934) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8191327264458147414166) (lf 114358336749576) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211529) (lf 1071971072335528016) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208417415) (lf 3260743) (lf 11208417415) (lf 11208417415)) (node (lf 30239724216359) (lf 7084333429808762830864) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581247) (lf 6641611587432091074604) (lf 1581247) (lf 1581247)) (node (lf 843877) (lf 792723703900438542) (lf 843877) (lf 843877))) (node (node (lf 17043571204107) (lf 864770297587589136) (lf 17043571204107) (lf 17043571204107)) (node (lf 6936768500368374268044) (lf 7527046284777389129752) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874309) (lf 819754093060210740) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638249700) (lf 114360350015526) (lf 15638249700) (lf 15638249700))) (node (node (lf 12147925139) (lf 10939334696) (lf 12147925139) (lf 12147925139)) (node (lf 134702591025331) (lf 7895981168451274506268) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728595) (lf 11141341222) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 17181802604) (lf 16577650871) (lf 16577650871))) (node (node (lf 119307280507017) (lf 963882476215304259) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362543157) (lf 98966650126366) (lf 4362543157) (lf 4362543157)) (node (lf 15101272279) (lf 7969741112153366380552) (lf 15101272279) (lf 15101272279)) (node (lf 3162391) (lf 8707800052675719594040) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 286727) (lf 3424537) (lf 8707836081472738623544) (lf 286727)) (node (lf 119309428007049) (lf 14362632278) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362543145) (lf 7527091324072197799966) (lf 4362543145) (lf 4362543145)) (node (lf 778333) (lf 882802293115224072) (lf 778333) (lf 778333))) (node (node (lf 22541129293831) (lf 3244363) (lf 22541129293831) (lf 22541129293831)) (node (lf 88859811120685952419553314) (lf 6715425569931664982032) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1564847) (lf 95669054717996) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 972874286065451022) (lf 1990885) (lf 1990885))) (node (node (lf 25840603750407) (lf 9663963152) (lf 25840603750407) (lf 25840603750407)) (node (lf 8707709976289488437388) (lf 6715398552731947221016) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57730333810761) (lf 864790089333997620) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040960235) (lf 135251071254566) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268876933) (lf 123156241842216) (lf 10268876933) (lf 10268876933)) (node (lf 103916265447573) (lf 7527055294175667142684) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 13288824902) (lf 14430134419) (lf 14430134419)) (node (lf 7986815065) (lf 17181884534) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 1335443) (lf 3211559) (lf 8560226106682844512324) (lf 1335443)) (node (lf 10478164998020038606868) (lf 83572547584016) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516139) (lf 117658348077086) (lf 516139) (lf 516139)) (node (lf 1810525) (lf 7969885227341442498568) (lf 1810525) (lf 1810525))) (node (node (lf 83572078723204) (lf 3318163) (lf 83572078723204) (lf 83572078723204)) (node (lf 57728185999399) (lf 9664266256) (lf 57728185999399) (lf 57728185999399)) (node (lf 869299194305118384) (lf 7527136367765052981292) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315693637) (lf 135249863294996) (lf 7315693637) (lf 7315693637))) (node (node (lf 9346855575561) (lf 819744752580083736) (lf 9346855575561) (lf 9346855575561)) (node (lf 96218744414351) (lf 100065759117336) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551661581) (lf 7527136373262611120182) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307833233612) (lf 118759604551736) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 47832447049751) (lf 810743601377476654) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424767508519) (lf 864776895194464284) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269854691524) (lf 1044936279022436408) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1711431637323710524) (lf 7969885242734605287460) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 11074084997) (lf 3391797) (lf 9003056061838852423768) (lf 11074084997)) (node (lf 999886538786652302) (lf 6420178585559972954128) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575925) (lf 1008901980485435432) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 107761535320076) (lf 6376054815) (lf 6376054815))) (node (node (lf 42333143965709) (lf 3457393) (lf 42333143965709) (lf 42333143965709)) (node (lf 11745452171) (lf 8264843990133075312664) (lf 11745452171) (lf 11745452171)) (node (lf 11953940559313576148996) (lf 810743595270570030) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892455) (lf 127553416003606) (lf 1892455) (lf 1892455))) (node (node (lf 114908697043081) (lf 864780749122306076) (lf 114908697043081) (lf 114908697043081)) (node (lf 97318457409680) (lf 711654505716105244) (lf 97318457409680) (lf 97318457409680)) (node (lf 130306960629957) (lf 7896125303430559924288) (lf 130306960629957) (lf 130306960629957)) (node (lf 202317522370664) (lf 114362497499206) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 118208171532423) (lf 12080930868) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802102669479) (lf 810734797835272222) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 1153002877594271752) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260675) (lf 936849889374634040) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764852231) (lf 3522881) (lf 4764852231) (lf 4764852231)) (node (lf 88255274414891845003001860) (lf 1008885487810969616) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 864795044384964764) (lf 1008911876090232872) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 141302345490649) (lf 101164599672846) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 95118293049477) (lf 3506557) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739125925) (lf 864774695634141208) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120453701) (lf 918829986596061230) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 118758262374436) (lf 16577781927) (lf 16577781927))) (node (node (lf 29139004465171) (lf 918823944785068062) (lf 29139004465171) (lf 29139004465171)) (node (lf 64324987412517) (lf 85766739132444) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750363153) (lf 891797947497889800) (lf 53331750363153) (lf 53331750363153)) (node (lf 958517) (lf 130856380121176) (lf 958517) (lf 958517))) (node (node (lf 48929945329673) (lf 963875879145463872) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339772813353) (lf 8264916051025648255006) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777753) (lf 135249057988616) (lf 1777753) (lf 1777753)) (node (lf 3244301) (lf 1062968271127281752) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1106053) (lf 3490077) (lf 8707908139066776682552) (lf 1106053)) (node (lf 7969822186296669536392) (lf 15033172035) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717107974297) (lf 864777994706092062) (lf 101717107974297) (lf 101717107974297)) (node (lf 12765570287955020955674) (lf 1044931879700856840) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 40134926016521) (lf 3490125) (lf 40134926016521) (lf 40134926016521)) (node (lf 100617059360903) (lf 98965710602256) (lf 100617059360903) (lf 100617059360903)) (node (lf 1441187619047702584) (lf 7084360466799689891884) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990887) (lf 1153051256509267982) (lf 1990887) (lf 1990887))) (node (node (lf 87420906365063) (lf 1008913528579162128) (lf 87420906365063) (lf 87420906365063)) (node (lf 11142328850567594852390) (lf 95667712540696) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 99135754527527676485877828) (lf 8265006135112823734324) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040943787) (lf 13288996934) (lf 16040943787) (lf 16040943787))) (node (node (lf 12147990677) (lf 810742501865848876) (lf 12147990677) (lf 12147990677)) (node (lf 134702591025301) (lf 6715425576528734748700) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443400389) (lf 15838961772) (lf 16443400389) (lf 16443400389)) (node (lf 7852597305) (lf 8560036937906308562980) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 872488965) (lf 3424553) (lf 8707908145663846449220) (lf 872488965)) (node (lf 990878240020267148) (lf 702640709391581200) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564861) (lf 819749693805658152) (lf 1564861) (lf 1564861)) (node (lf 761933) (lf 8560226073697495678984) (lf 761933) (lf 761933))) (node (node (lf 2885787659) (lf 3473761) (lf 2885787659) (lf 2885787659)) (node (lf 57727112224777) (lf 117657408552976) (lf 57727112224777) (lf 57727112224777)) (node (lf 1153027620231119024) (lf 918828887084433452) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6778560549) (lf 8781478922788425629716) (lf 6778560549) (lf 6778560549))) (node (node (lf 1224988445433233416) (lf 83567716098072) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 7010555477762724118670) (lf 105563317338136) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939107644646129676) (lf 12214403126) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307430383788) (lf 134152767569976) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 87421443301523) (lf 918829992434565166) (lf 87421443301523) (lf 87421443301523)) (node (lf 93694038668630720082395158) (lf 918820090991411228) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269451923604) (lf 936857584546742342) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 17248936159) (lf 8707908128071660404772) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 13221601413) (lf 3424567) (lf 9076897090125446414440) (lf 13221601413)) (node (lf 303139) (lf 711647910793822224) (lf 303139) (lf 303139)) (node (lf 4094074925) (lf 12080021544) (lf 4094074925) (lf 4094074925)) (node (lf 1827031) (lf 129751768203276) (lf 1827031) (lf 1827031))) (node (node (lf 86321394720907) (lf 3408249) (lf 86321394720907) (lf 86321394720907)) (node (lf 24741897609229) (lf 6641539518842936737816) (lf 24741897609229) (lf 24741897609229)) (node (lf 1026932878448541828) (lf 8264952088618760306734) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927751) (lf 6789140491931134230550) (lf 7449927751) (lf 7449927751))) (node (node (lf 936828446616682632) (lf 13087506460) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1466419) (lf 6715326497336932417564) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 963882476215304264) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7718199347) (lf 134153707094086) (lf 7718199347) (lf 7718199347))) (node (node (lf 7896026205551489900690) (lf 918834390481076278) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135801968418967) (lf 918821190502776862) (lf 135801968418967) (lf 135801968418967)) (node (lf 122610110881943) (lf 1153003977105915912) (lf 122610110881943) (lf 122610110881943)) (node (lf 3416479) (lf 140749837828152) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9597689991) (lf 3227973) (lf 9597689991) (lf 9597689991)) (node (lf 125906229436549) (lf 7084324422609508073488) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592287) (lf 123151745351720) (lf 4362592287) (lf 4362592287)) (node (lf 141302345474257) (lf 118756785979406) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 6346382602072256233604) (lf 734173610343907344) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577765) (lf 963853888912687128) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933703852103) (lf 112161863598126) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274537) (lf 134151425392676) (lf 7047274537) (lf 7047274537))) (node (node (lf 10182728842672787832836) (lf 963857187447791646) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 64325255864341) (lf 1008892084880736284) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085556881) (lf 10403020812) (lf 123709085556881) (lf 123709085556881)) (node (lf 134706416615604) (lf 129757942218856) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10330573028832560988180) (lf 589859) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953558553) (lf 7527055295275178770462) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973401673) (lf 6789140484234552836104) (lf 5973401673) (lf 5973401673)) (node (lf 3440913) (lf 1099008063262589036) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1597573) (lf 3440927) (lf 1153049060304551992) (lf 1597573)) (node (lf 237595) (lf 684626310882066448) (lf 237595) (lf 237595)) (node (lf 864792845495992472) (lf 8265006123018195828766) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810587) (lf 8707691939896383438856) (lf 1810587) (lf 1810587))) (node (node (lf 79791760605869319544422404) (lf 3408215) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1035927981531652258) (lf 7527091316375616405520) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 175926223011896) (lf 7896017206044386557996) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925315) (lf 90169885884436) (lf 1925315) (lf 1925315))) (node (node (lf 96217938911367) (lf 711652308504789016) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318524510375) (lf 810731500642664472) (lf 97318524510375) (lf 97318524510375)) (node (lf 15772262603) (lf 1008905279020531764) (lf 15772262603) (lf 15772262603)) (node (lf 893035) (lf 15839133804) (lf 893035) (lf 893035))) (node (node (lf 30238650343447) (lf 864785690951942188) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424759972) (lf 98966515908636) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832836757) (lf 16510050422) (lf 14832836757) (lf 14832836757)) (node (lf 1693418338862825528) (lf 1062946280089419812) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 1409392645) (lf 3309867) (lf 8560262136579375169606) (lf 1409392645)) (node (lf 1302559) (lf 6715317483540607893520) (lf 1302559) (lf 1302559)) (node (lf 1564851) (lf 11543085096) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 1153040260990173192) (lf 15101305037) (lf 15101305037))) (node (node (lf 11476787339) (lf 3162467) (lf 11476787339) (lf 11476787339)) (node (lf 1400875) (lf 6346382606463792283672) (lf 1400875) (lf 1400875)) (node (lf 614467) (lf 112161729380396) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 1153051256911921172) (lf 15638241445) (lf 15638241445))) (node (node (lf 1225023080250834952) (lf 10200834072) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 8781505959783715618958) (lf 10201137176) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886871749) (lf 7896125297933001785398) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943791) (lf 114362363281476) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615985504407) (lf 1008913530592428078) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104730989123407757334) (lf 112160655638556) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106488855) (lf 1044949473161969744) (lf 48934106488855) (lf 48934106488855)) (node (lf 140753998954686) (lf 1044931881714122790) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 7231862348606289805445) (lf 3391803) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351843) (lf 774698303698042896) (lf 1351843) (lf 1351843)) (node (lf 499757) (lf 100060390408232) (lf 499757) (lf 499757)) (node (lf 53332555800657) (lf 17181016076) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 112710479093899) (lf 3539321) (lf 112710479093899) (lf 112710479093899)) (node (lf 11068532865973856059428) (lf 7526983234382605828120) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 98531217821732469624815622) (lf 100067235512366) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 1153022669743390742) (lf 16040927463) (lf 16040927463))) (node (node (lf 1543675923) (lf 810734797835231262) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 86871887822876) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 117661435084876) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880275) (lf 127557308317776) (lf 16577880275) (lf 16577880275))) (node (node (lf 1253401) (lf 1008913531129298998) (lf 1253401) (lf 1253401)) (node (lf 7010591510958326464662) (lf 6420241643651337650206) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164759) (lf 101164197019656) (lf 135804116164759) (lf 135804116164759)) (node (lf 3547567) (lf 1044943977013116998) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 3162439) (lf 10134610055) (lf 10134610055)) (node (lf 1026919682161262724) (lf 8264916043329066860560) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575607) (lf 14362001448) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564942032) (lf 135249460641806) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7527046286980775231620) (lf 774698305241579536) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304812884133) (lf 6715389545532692463640) (lf 130304812884133) (lf 130304812884133)) (node (lf 48933166964745) (lf 123156980039726) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047028777) (lf 101166210285606) (lf 7047028777) (lf 7047028777))) (node (node (lf 10268876947) (lf 98966985670696) (lf 10268876947) (lf 10268876947)) (node (lf 93091568025198314593337364) (lf 7084324429206577840156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159329734800) (lf 10403086356) (lf 123159329734800) (lf 123159329734800)) (node (lf 16577880247) (lf 17181769832) (lf 16577880247) (lf 16577880247))) (node (node (lf 101715094462613) (lf 13690830883) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825655833) (lf 7084360459103108497438) (lf 3825655833) (lf 3825655833)) (node (lf 6510288921) (lf 1153011673687425032) (lf 6510288921) (lf 6510288921)) (node (lf 3195157) (lf 1153030368606601272) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597575) (lf 3195173) (lf 7674737355146901635140) (lf 1597575)) (node (lf 1269907) (lf 6715299469142098378768) (lf 1269907) (lf 1269907)) (node (lf 516157) (lf 1008893184392626206) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 7969876220142187741192) (lf 1728715) (lf 1728715))) (node (node (lf 84122371432581) (lf 3359067) (lf 84122371432581) (lf 84122371432581)) (node (lf 31338833174565) (lf 7527136352371890192400) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115557171377) (lf 7527091331768779194412) (lf 106115557171377) (lf 106115557171377)) (node (lf 8929278100447367282850) (lf 114359142055956) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 783713206245908618) (lf 783709901133471768) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 97318524477583) (lf 8264952076524132401176) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679437) (lf 117659824472116) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 2097328) (lf 7315497005) (lf 7315497005))) (node (node (lf 47830836371475) (lf 11543273516) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002857885867424645268) (lf 7527091322972686172188) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443482309) (lf 1044925283906158628) (lf 16443482309) (lf 16443482309)) (node (lf 208914994790492) (lf 1153022670682914852) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 4630683653) (lf 3359023) (lf 9076843033735778336848) (lf 4630683653)) (node (lf 10551960982613777399822) (lf 85771570872336) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1466523) (lf 95662343831592) (lf 1466523) (lf 1466523)) (node (lf 14832738461) (lf 90169349013516) (lf 14832738461) (lf 14832738461))) (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 702645109585575960) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663171) (lf 123156845821996) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 101165136543766) (lf 16443547845) (lf 16443547845))) (node (node (lf 97316511015049) (lf 1008895936929988632) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751783057) (lf 8265060162915189489688) (lf 106114751783057) (lf 106114751783057)) (node (lf 130306155323589) (lf 918839882200711232) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976913) (lf 130855037943876) (lf 7449976913) (lf 7449976913))) (node (node (lf 118209782161559) (lf 864790095440904244) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669491) (lf 123155772080156) (lf 135802102669491) (lf 135802102669491)) (node (lf 103366625961301253300994070) (lf 76974940848136) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17248813248) (lf 8560262118987189125158) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 2617319431) (lf 3408193) (lf 2617319431) (lf 2617319431)) (node (lf 1351717) (lf 864770297587630096) (lf 1351717) (lf 1351717)) (node (lf 12953559197) (lf 105557948629032) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401457348688) (lf 82472901722126) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 112709673787525) (lf 3391869) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390292645) (lf 774702701744554008) (lf 97318390292645) (lf 97318390292645)) (node (lf 117661100425350) (lf 7527136368864564609070) (lf 117661100425350) (lf 117661100425350)) (node (lf 16577847527) (lf 101166076067876) (lf 16577847527) (lf 16577847527))) (node (node (lf 14161207443) (lf 864777994168983582) (lf 14161207443) (lf 14161207443)) (node (lf 16308953267) (lf 783712100156768284) (lf 16308953267) (lf 16308953267)) (node (lf 6510223437) (lf 10402988040) (lf 6510223437) (lf 6510223437)) (node (lf 2007157) (lf 135253889826896) (lf 2007157) (lf 2007157))) (node (node (lf 31337759301641) (lf 918839882200670272) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651826838) (lf 774706002158518302) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571222) (lf 118756383326216) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293449) (lf 1098992670099800144) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355901063) (lf 3293511) (lf 13355901063) (lf 13355901063)) (node (lf 30239321546759) (lf 7527055287578597376016) (lf 30239321546759) (lf 30239321546759)) (node (lf 12819292335) (lf 6715398563727063498796) (lf 12819292335) (lf 12819292335)) (node (lf 827427) (lf 6789140487533087719438) (lf 827427) (lf 827427))) (node (node (lf 17043571204103) (lf 864770297789153296) (lf 17043571204103) (lf 17043571204103)) (node (lf 8707709976289488486564) (lf 94568200896536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535120437257) (lf 7527091336166825705524) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638249700) (lf 118758396592166) (lf 15638249700) (lf 15638249700))) (node (node (lf 86321931657349) (lf 4832387112) (lf 86321931657349) (lf 86321931657349)) (node (lf 99517816152213) (lf 6641611578635998052380) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761491) (lf 1441819) (lf 1761491) (lf 1761491)) (node (lf 1112522164304265398) (lf 135255903092846) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 119309428007063) (lf 1008918477656555596) (lf 119309428007063) (lf 119309428007063)) (node (lf 31339638497305) (lf 7896017198347805163550) (lf 31339638497305) (lf 31339638497305)) (node (lf 14564384921) (lf 8560036922513145774088) (lf 14564384921) (lf 14564384921)) (node (lf 3211543) (lf 8781587028970692018232) (lf 3211543) (lf 3211543)))))))
set_option maxRecDepth 524288 in
private def p37750 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x231e0458dd48fa71f4c46350bf88aa42fa86ed0752185436e22e84a6a18711448615083882641aa41fc3e1101710f419c47d984b6097422147d585820c0a2a2c5190c490856841856f0ce219a431b855b0f7a20fc10a8d410a8a1f54866880b1a5e101c225846b0922217c3e788df0fb21dc43dd87390e06424c84d50d38dea1d2a849c7830f023d8a3ecc46b080e112c866849110c61f4c3f8885f0f9e237c42e87d910960b0486990db032a424c4988249069e0ec413d90dd06721ea439c8f310e060de47ba90df85463bc286ec19521b2437420d8f271bae078459b50dd84160dec10850d980de0294008811aa127101c86982c1089610fc6c58d831b2e436420d87a921ba1b9c3818d8d0c66424a86ec221043a35f419c80fb023601bc09a820b05420e2c6bd50db85820ecc1db834f04f624c486d8d78a1a7105437a8f2921a63cc286dc21d0442365c3d4833900ee046a86cca8b0dea24c46c68d9721a71b6438150d188d642aa866c3fd0896125442f87cf11be430e31987670f4520ce2359088901718dc2b7844b10161c544198c56a18318cc863480b8faa312c160844b042e118462b846b07e218cc247885f0f9e202c46f82290f4602fc182826d21b21c14310893106f23c9c3c68f288fab43443ea4c9d90be2a56470880a8fab112c3ea8a95106718cc23583f1218d203e856848e8fab112c10b86330f4a237c47387cf0faa217c407849504520fc40628c9c8a8b350410a854517611f0e3e18833057d42763b887310f75401e20b8f0a8a8b427483390c120ce113410d855b08c608cc24b80bf0a8a401c658424b822e092a803c409092a1c7442f88630f9e1f4c41c88df118e43243d0874d056e1e34221837b200d4276833844d213a2c8c57d846b0e3a42cc8668b16a13b419c84e90c3092d433e0af8248a13b419c0c090c0908f23844234e4b897e13043124c9181d609ac182492d86f224c210acd410ab624b48678215192242742268cb11c961c745d88f650a8a08cc861c4632183344c1fe90d29c9718cc38e87a51eca237c2a287cf1c96217c06290bda11a11bc527509da17a42ec1fe8d129923433c2ad892d21820ff464890bb1a2532463c8879307fa32442268bb1213a42342378bdf0c661c743d190a7a0ee1d32648c223214e11bc84688630fa6344c46384630e9a1c7464850c1a19e42f4861849510be1f3c41c90d306c60d5c2318c910466110c22480bf056e432284ec44d21822ec2848c71d1e55085610a821b0c42362c2268bb12122360c84e840f21b62b52848c78b0f261e446cb8d8d2122364a86dc46f0926217c3e790d98c66202c46f822721af1e8c0b1875f0b55433e86786211b1617c46a8877d0bb61eec2ef84bd0dc201fc27050cf881242f486790d2a1ab1134237871d2165434e24a885f0f9e237c2268d130ece1e84868c71d1961433e20490c3219b118c865c18f092d432638e82daa18711348618bb0a18f1244862d0ad0f49430e24a90c190be1f3c46f8cb1217f18cc38e87a4a17b419c226909d21770d5c498509d892a217c3e788df1a261d9c84e50b788de1d9c855c491215a1e8a496d0ab154e087412580fb212a113485b8abf0c6624b485483571262417457d493185821184221492d8c66085c10e824b022a092403b81c1212a24b4498802b089a125442f87cf1016237c26682270f46058c3af85b0a16f113410e824b01f609240e48409092a217c43187cf0fa6202c3f88135216e079c2f88bb32173085c3198226a16f087412590b7049142ae10e824b022a03ec12481c1039201dc84a9067154e42ac57d8cb3081217c485bcf131e4e0c9485a50ab8892065438e90b7126224b485550b78812125442f886110c61f3c3e887d311be201c3f888c70f4204cc3a680bf0f1a08bc0b181eea16b0f243dd50b387fa1d9c858c48f215f1e84856d07510bd42ae01580e9031a08ba854c40907fa2c5a853cb5315aa2fe4852c4630302125a851c46121430d2c181509f88da11ac669509984fa3bd2844c351076520fe5538ce91a821134236849310c61f4c3f8883f21120874125909501f62cdc09a808b18d542268448ce8907f33a46a0844d08da124c43187d3118e217c3e788df10ba1f64425883f1a5e0fc484c9089823e422460d50999a5e33a410e82490496065407d90990f761cc43a4874b06261c742158cb10766419c3c0909d9762426e31987a2a13306546978771076e09f463550978312084a84ac21d036e0922849c78d0f4542463bd908f8d661bea846c44d0925422e40e882591b22092841c56f154e420c2448487023e306c2458ce92113040c843c34b1cc942160818e64a1071ef46a0411f823e006409048678fae219a45bc7c3116e1a02421c8c910853246833849715f6060464848c186262304840c8eb107d41fe0ac802aa0fb0874125507b8afe16aa83cc7490f4a41de461907591c2237a839c21908de124c11f907190ba41be4758812a0db02fc181506b88b6129a834c46105fd419e10d80ed20cb1194119506388da4186225821709260314432822920bf1f54407505d842e0314114905b8266202c47087ec8463086c0c18230a0b31a54346821d049206e40db877e892f086c1184495892e107c24a5057842e18b422582268cc70864322846f0479198633186070cc141561f7846b0929) (ReplayFast.packedGroup 6 0xbec375859907050bee35c916d1b19001e35c87270e52419c28f875f0e2a1cc417d87af0f521ec42a69175098a0bcc17782e30fb2110c1a787550ede16542ce836306fa0d5c725869f0e721b5c37080070f7a1bc43e787470dea1bcc62b47cf91861f3c46f918d23062e92378c6f107ea2c8e37a8f288de32dac37888c58de631aa378c7472326230a003c2cd000e3d2c7ab8f3b1e52139c6928b22800f1efc2fe85e70dea1bcc3788b231a4a2314003916a9a4b0fdc2048d24800f094c7228edf1e423a6c01b80af04d212cc003816522e3003440e88d90f812c8e3df85fd0c062c8c5958b390ee60fc4798516ba2d6350c692877307ee3cc28b5c2170812112c84f8495085a217487ec8eb10a9131635c87270a9a45d417d872920ce0b3428f875f0e2a1cc48b88433087a0b04173873b0d1e1b5c3b7859d06c60e548c0916b1e223a647868edd1e2a05a425986a109fa131412790fd04d146563798f14a2d745ac1f185e715da1bd43ce88cf23271f3c46f918ca323237c3e7918f915619728c6c6330f3d462e2368490a313112c2485181a3124602858c77311a3238c3cc87d18fa22342462cbab118a113484f90b0918b1bcc462518987c6179c37a88c58f3a23443e888c50e8d461e22687a0a30b1bd43ce51838c561e7a8c0d181119e1f3c46f879f0f4218ac2268b6f0f7a2d928c0c3e30bce1e743798b66a2ff1f3c46f879ea2fb12cc262517b91b221da8bccedd1e2a0a8c77a51758c2e188c2a851718a9a1ec43d482fb0d721ca48ba9170a2ef093c13251758d720bdc221875507021dba8b8c2fd08c211743df860321d645c28b9c071014545c620e8f0b1e3a1e2478a454d8f5e0bec35c87270e520bd429d854d1b02162e2c58624945328a450f81a7142945be22987a0a2db1b5c37d516b8c06104c3df5167875a2b9217dc6b90e4e1ca43d787a90f620bec30b86230ce615443df82f522d6459c3b7516b886a129c3108617071e16a28b3c68f0dfa0e0e6cb8d8b0f0e363217dc7b10f5e1ae4394872707060bd429d854d05d20bec339862508861efc3a984a706fa1dba1c1c7b10f5e1ae4393872907061a3c3aa863b22cd45a625986a109fa13128b3c7b10f5e19cc3df845d22cb1cec160844287071ae43b7863b08c219cc2a887bf0c3e16a41c78383094e0b8c22151638a6e151c3d7858f0c4945861b586a3007a099a8afc2c1016e04628aec1b90ca2093207cc65309121ee207ac0f5002203e28adc561026542562409094a29f453c32e51598c9e1df43db5157843211cc0cb823ca2ab11b4846515388ae1c843d251518cbe453e249914d916222cc4324249843a09228a4c64b2291452e160833b066941e6317871b20f145263de914788fa1ee289ac5c10963226440b44af84ae011c360838d04ed02ae258842f095d02a6055800f01513bfe03880a89df7008400d865102353aee386851c9cd702d429a80f289cb01fc27248078676436a2ecc8d3100d139625e85d90dca139226fc4870f75048635b86fe810f017402f806100b601640438e6b1d823c3c77d831f04b2450c7a581210dce3d443c48f23078a0a52090d1431e9609648a2829d1e460f543c48f5081131a8c1324087824a017402f805b00b212f40438d791cbe3aec75e831f0dd20484272910f0ca212041244087810e0214044812500be016c02c914909be1ba489a91451dfe451c8a1914b1ce13bfe3749145226a0c7c77f914b9cde1e4c733514584b2451289ac4bd2269452688f8ef49dff0964374831f1ce23bfc2715147a21e1ba425e8121039213928a2c3c505353bfe77f829a8b3f163c2cf8624a287096436e8298864f02dc1938118a07f0d7c221503d8c761552271c4bd0db6138a800c35707b13fe681e8ff91ff61e1c800503da07a40ec3c5903ea07b1e4c3c4903ca28300840e6513782b2074277fc1bf15d1137e02c84df226e3bfa26fc4bd09bd44de02c91371e0212f48a184e50dca45028a1c059226e3c042ec91418f0e3c1a89fc57f0c491fde46d87f6a27b1b0c02a84ce90e7229c439513b91b6207a89cc7510efd137e2e984dea26f1b6c89451358ba6138a411c15b08851f363e68822a26700ac05ec221017944c618e8317088544be25e84dea25312f4270511f897a44a23ebc81b0cbe1f5c45a4813a23e204a896c8a90cbd44ae14e86e30dce1eea894c6e909c1449e373829aa24b096414e512382b2072a832c63920c944862328230a23f23ac454511d831a05ec015511b82ee061c01551198d2a1dba118c63d0461445e31d85a8a22b12f42725113a202197a888c4bd0dd2139287fc21b21fd443e12c86e90539443622f84aca21715fc2d7510990de1f9e46587e68013086c004487182e221c43fdc8bf0ff5441e46d886ca20b1ba414d489591d62252881ca95115520e64708838a20341d445548998fa2226287fc63f0013117c11940078012001c00086af098a099c87ec873114e208287dc45d0fa9227643688db1139419e31f9066a1f30874110811aa1ef1d9c22987a2a1eb1bd41308f94a1e71c1c39450f19092234c47150ef85820cc2876c6d90df543ae359876f0d1e1bea382c7050f1a1e3c79347059e521e447b147038e061a0c38250e99e5e3da43c98f72a1cf10041308edea1cb417c47350e3817e1c543ea50e191be1c743e788c30e99)) (q (ReplayFast.packedGroup 6 0x229c40147e9914e1fa2446c8c91119220e46488829063232441847f191921fc2424c8d3109120be469882e906f238441b483591c220d2445c8e11115215e4758856909723ac4254355917e0d5228ac8cb0a291f1e46587c6910f232c44947e591b61f923e0c8d90f811a0645e868090b322ec340460f914a183a42bc89f0c1d2116451860e906f22843074515910e1452216c859085920d642b842c86ab21141aa42bf906e0afa3e3c835057d00363e3800c8f8b1f1400647c18f8200323e4c7c900191f2e3e5800ca4ef1a54394522f843648ba93ac6e109b948f6033923ca4e718e48d251df8bfa477a901c06d24050e7e25e839e853b096414e51c584ae4712132c6a904c94076036901ca2bb08748ae4ebb897e3aea8b0c2ad22c1201e23c8806a28b01f48a2432780f20c9a832c21b20c9058610f81608597096c165429984b20a6214bc259052d147625f851c845b086c116422f843608ba11ac21b046909e612b827884ef095c13b427384ae09ca13ac25704e90a5612c829486c309741b0427184ae09c2123c21d048d093610e824c848b0874122509b88b2426a267c4bb099d449e03e9126a40301f4900521784b6485a8acc48322b1443e040910ea27b12ec89e52718a82133a937c57f0bb53bfe09f8efe860f06bc0154301860210cc18344c7827e47ea01fc03f098d49b603a926b8dc244a22a5c6bb0a9549a61a589310699499e3268604a17711fc85d482d90b620b2932c3bb0885498e02491e8a4c30284008811ca24f09641ea9126a4bf09641e386e7052d0a6e12c829b05320eec898520f84b2483a2e8c6e50ba1131e25986a1098d497664e848ca4ab12d492a51c3810244422d0c5a12385496e25984c68517094414552178e16485a92cc3c5083546be03e825907aa46ba882c2592209495e01881e7012d49562db84d6a20b0f148825253816a1892928c07b2229483e373920ea49f1c24312524d8e0e1c9a0d6c15703ba06b2922c201248916362c686248db71b6c37d524b8c7616aa924c6db09c312f403a84e0a44b07fc91252478406491602280a6a487192c33b485591d62154216524188c20e72909c6d9242548c6918923ca47f1cec34a877ea47b1b3c26a523b8d2a1cea91cc203246f0114051523584b244122d8c1f5014d16b62d686130b6148ce22e82fca46304243f5887aa45f18f4117522d8dfa48ae342873aa427484c3bf522986120d1a913c6dd23b11ff646c87fc8a9712ec027854aa44b17541e481ce86f70e1c1bd8442a447055c0d652218d221a4c015521f877a110a90ec309023947c68f8887e8a97152c267521b8a9214e431252198c9e1ee290bc31905c602dc16543d3879a0f4c22148b991b622e434052158db64762909c6870df9484635886fca337094402f86d32335026e383872a8133121c22140018132000404d520f878e0a6a906c4b3006a131a905c7070e7544de0fb9136a4131ac490251638592110a436d16310d9481e35992058dba1bf2901c2510daa0a2a900c6dd228947fe12c829aa3fb122432987b6a3f7081c05451f9891247de329824885e30bc41708442a3eb441c43c51f38efe1b7c8a451f1914e20aa2e7c2f50a9603ca2e5c5cf0b9618922f1c4b30d56131a2f0c5e10c32178a88fc081223d47be2ff91ed8afe177a8f5c7510d7e1a7a3efc8a70fbd47a60fe83df80e2029a1eec3dd086e0f7a8b0c24f22c1479e23e9082905320a43f5c8cb0fd54796009800f0395478e00781cca3c309441528289231a025a26ec4bd09b9200645f8800873f01ec270439b873e10c41cd51df8c6a19243395105810244128eec1b90ca2177a8edc1830c7a16aa2e8c5d109b9476635a86faa3af120c3db41d383a63a6c0f38f2683a707940f58ea0839f074c00d81cea3ab0fe48e651d3a3a6475477482ab1e51475615782b11dbd474e6f08dd7055a37428e8c257009a09c28e7c46f0c8a453a8e6c40b080e2c528e5d1cb1d423c9c0ed8ec4a397472c74d81e31d21472e0f481dd1d7d1cbe0ac81928e5b1cbc342872ca39318bc06491530e420b6c8e3c8e51077232441d483d91d24324434883ca38b1b0c13c51c38b2218928e0c0b101dd46fe3a8876ea37b1d4435f876e87870f0c1df8442853b1204242829ca377192c3394fff88fe0f5a7fec6bb0a961cba7fdcffb1ffe1cf47fe51b98ad6158c6ac4265849e00e41698264a36f063c1cc51b5816204728d9c0b1023146c605880f29fbb1f64221875906c13f6e7ed8fdd0e7a3f6287ec42d21fa2372867c21d219e18920bdc17b235146be373829ca35b1ef433c514b88f2452a8d5c11d058602c4182467b88ba11f425646798cf6184433c484f91a6213a8d4c63d092d469e17f8307058603c2119c21b046546963268672a34702c407851a18b021d728cfc0b1023513162628fd8a33b096c161802a91bf018446f519b874e0a2a8ccc479094d412e00e869ea03b1b5426ac4b509a9402e80e878f0f1a402a80ed01d0f26412a8cbc357088540161ce841c8f071e143c19004a3270964371869ea31b20943ed518180de457a8b5c095103f207c8b1c8db0fb93f862c486249fbf1ebc3124891a2f6224246fc4b509aa025443bc87711b21f6a3e7c01b0042046a378c2c1065d15362b58a64898b3f7c3c08fe085f719543df40078d721c9c00387a922c6) (q (ReplayFast.packedGroup 6 0x10b2000c097010e0002216c6cd00be4a44145835108e20c4c421842ca5df158c97752fb8c961eda97cc07b24d522fe03c88bea5ef1a3c91d4549809e152426752f58062140c92d52f3809a09d2978c6c300aa09d2977d17d23ea407240fc81f04cd4b5e02892d6a5271abc94952ed8ca241f2975c00f04ed4a9e3618055254d4ba614c90bb23fd4b9e44b85bca5cb1c3c16552e3806a025a970c38d04ed4b7e2e685c70c494b762988624a5b70c2c94852d98d6a227e027889ea5af1adc96ac38b04ed4b4e357917ca5a3145c38952cf86ae0f6a966c6d105114b2e0a1811c85374b2414d868304ee09d41bc82df2262110c1e08294a5930bac1c28270a58f1ba414c52c585be110a049c05b247a21dc04952c38f821f8c06652c183fa45ca95fc04701494af603483a505154aee3388578a5731b0413b52b78c22177a95ac68304e94ace0728552a56306cc0b052af83624672956c07103f6029a955c6190ce54aa643a87cd04cd4a9e8ff829904ee42ec13a52a58d8609da951c2ed04e94a860238270a53f01cc050529d8a3e15d294dc04901494a660c08463252f18fc24b52958a8215ea949c04124b544262918e8122120332948c6cd05520a22947c7dd0fb644ec412826722ee0a24145844f06ca0ae42388835109a0eca946c05f0552495a2acc7bf09361eea2a9c5530c2a156290ec6d500da209490e8288a24b0cb43719124917f0cb445f458d8b2e163292ac06b24a947c620884a685d30ba438591f0a51711dc25452898cba20dc455528786ae0e52942c6e705314a0e2d28396a5030d7c8d0527f85921a7a93ec68d0e4d49ee38791f181660b2a8f0c6d724154756358916ca2671bd45764891a03a22442b650e98906110a864ca9520ad3e9e21982329ddf0ef40e84ee390ae202275cc6350b5139fe244867d8ca641f2084d1d50cfa042473f8eb89d0705f40b04e81807643a273fce7f166d30166028c1d032e34c2602c19b0332301273fcd510336066469791e1183539f60cd84d69cf71bd46354e61885e0f82475c0490d6a133a45ec61b0ced21fe1ab83968fd701cc053467d8cfa21fc3f581451cf91fae45e887f23d60424475867d0086398c7308e7b1d02081c73f8e83054e1faa43fc8bd23d623ac33e81090e06010c43f8e63028a3b7243fc20710fd3b4e22f84969da311ec122487f9d723b7c76d83a51dbe3ba476d82a70d9a0194145882b10fe407477147eb874a1faa767c35902c123ae77288eb24f53a5e35a916c9cc701cc05248eba3d6398c10188ea9cc7042473182070b320e6c7d386b5244e3b3c74b8edf1db63bbc1d2836f1a020f7436c91d89d9f3b3c76887850e021b647694f9386ba0582731d1eb11d723ac77248cb91963e4a33ec67d1cc53a0e3818e8293df18fc117467d9c7e3b9408491f1117a080c93d90c923d63b8475c80ad0076148c33e467f90de19fc8be467d8966018c6a889ef13e22a9c4fa809f013a44cc60d819f1dc61f043e5886b110219f293dd1eb1dc6139c7705279a3ea135a938c63b0b52499e30f85509f4b194c1234fa38c3619ca773c073119122f68f58ee523e23b9c45e807509c63e947d184fd1f5547c68ea91f10406081c2cc839b1a26499c76f5133848e186489952679d2e0dbc77751f1a3d647c2901c64d048d47c68ea8ee7821235447718ee70b6e3ae28f5c075225d44ce1228247086e10e430d8161226547862408244a3ab1c0c7d3cee523aa01d47d351d59dca44bc7d34fa18a3202f241fc47f107d19f68be867d09a904268ea80710212004c0e881cd09023e84021804923d547567d08109008647547724fa180e23e8427181090092004c77288bd03fa07340e8848124ce41f27d0d1e100e2042400981d1039a1204772804900863e848f5cee520fa184430d85511a9a3b842918e3ea3c33b94084804900863e848eac09f154e432673181291c7d3e86038912f21923ea427e8fa09f4b141c27d8fa4821301c408480a703f63b7a8e4c85d092145a62f585f7167144ae837823c91671b2c26a487b8dc24452084d1e902111fae80e91f12405042677288b300e244bc7738e6311d63b8c0338d510b6a3bc436c80a5224e049476d901d10f63b743f581451c7e02b40848309061648b477648b380e244bc8f488b31dce3b8c7748d5118d616d41538ef1224e3b6a874c52322d1432627884e71f49417635d84ce9f4f3ba42788ee291d73b9c2778ee291c3033c01548dba0ea42fa46cc64d20f9234e31c822e905304244148288916722cc7d384f11f55232e7ca82a71f11232619088bf8dc60a6245ec8bd1f4e139c7d148bd89f613bc7d048bb8ff60032459c50709de3ea2458c05f23c1229e22a905c914b115c8e440078e0e001a451c2592255228622b90c88e0b1c14874489f897649c2449c4bb23d521a624591d48f071e043c14089849e0222113c217044d08e610c8238847f086411f4269849e09a2133c24f04cd08a610b8228844b085c11244c989661322419c3e5106508f610c823c8477086411d428d84a20a3226bc4b509ad0a261288288850f0944143424b890a092a269c4b509a5136625a84d8807f140401f485390d2214a40dc8691035204643488108fe721a43f9484591662112447c8b31161216e459888e8f97216c3e547e190b61f823e4c8a70f9121fe453887e9007) (ReplayFast.packedGroup 6 0xe0aa3fc07328fb51f46c0947b28f235eaa3ec6b123aa43b421d861d0f7536b66d68db2a8f3011c92b443fa8f200b40248047008601146c0843f0d0a1a34a3e82cd0e4635bc6bd8d850d5e40146c4947f04d220844398e810dfe3632a3fcd7706c60dc49878d92a8fb51f4a3c443fa8f210fca3ec6230092185c0218d81200a15443965005829602a221fc0a928f2010c6c080490c46185c0a583410aa251e40228047086a10fc39386b9200951e6053807328f21c0c6bd947b9afa0a8c6c65479a4ae3602a3bc6df0e75495e17793ce90db21b492b52e18d824b82a3ac7dd220e496a845d08b22ed135627684d4a8e7012c0775471828e51be02180a4a8db1abc020916ba2d645daa35c325023d51a61508094a8ab087c1109454a8cf01f41e2829490530c2c3688828a8cb003c091546380f2048aa30c63308b21e92a2fd07109214b1e04092c6a8b7516c16b545d8c661e92a2dc83b10c522ee45d8170a8b31b84905530183c216dc98054418d760124a20543ba87636126d4c4f109fa36a2a2bc21f044212ec024802a9b5b139c6d64a3b954a28ec0658a70a8ab095c023802aa8a71b643dd5119a2321ca246dc8db11551b3e36788dea8a3422c144544f8e0e513635e8728a897005c34f409b8d76026aa24c0530e5d026e29f809a89af018426b51938e0e464aa23c68d0e55511613582fca8871aeca20c53f099d07ae03082ab03d6025a910c21f04424882a1cd43904c950fe3609432a87b012402285a8a877361c2758d8ca87320843ef8000a86f1914a0452238b660e8402e81d9244550d623784908477066411d52a78dd202049535433871a09caa18c0cb045150be35d86b90b4d50b631590c6909f213c430542b8e1a1892a14c25b04b20cbaa13c63d01721892a12c62d267d508e0e181c7005550862bf85e4a83f0b1c19a541d890219440e48248a83718b4a035419890206dc12254178ca206e412454158902071412254138c5a501c881865ca82318b4a0391030cbd503e4098660a81b198409987f38fe622d2a05c61f0c36177aa04c23f05bb204c32e42d985ba108c16c53f98bfe4fe2a03c455018a08a2a02c5790aa5500e8138e2f09da40caa00c07b0bc90cde32787b686670cdc21c8332a7ff060c91753d188c64f428a9c629269e454a9fec2150ae94f6e3be93daa7f70ff41f88cfca7f3060c2d453f7890e1ee29fac449091d4fce31c90a4a7e332cc38f8d4ea77f1d9c22b871d0f42238c472884910764efa9f7c0bf02c6234a9f6c0e3045d4fae32486010ce54fa623e87bd27bd4f9e3738296a7cb02fc11653e38c5643da9f0c2b9114943d613084010dea43d42528f9a840b18e422f849708fa1ef4325820509554f7e22d841309554f7603c8294a223139488883d8a7b706fc1ed53258c064c929ecc64b0ce94f5e37a8feca7ab1f4c3a653d38c9e451a9e8c18104594f3e35e8274a6c7058c9b153b988f24ee29e6c62f0f494f2e1478418a793116c25553c791a2426a921c7bd24854f1603e8294a7871af413953c184fa0c32878d0f106e94c8e31a9322a353117c8d453bf84c20b5c2158374a77b0d441f58374a777038c87f53b9867e420a9dbc2b905b54ed63179152a7671124450842721654ec6247842506ed4ebe5fc876706ed4eb63b983b2a7570a3c7ff53a98f9221629d3c71b0f4947c623b91f0a74b15bc98d53a3911e23529d0c07101494e7e23280e1045a05cc0bf93170c2a0274015919d26ea04fc05e539d91ce223c9cdc55f0cb14e662b786370ce54e5606e9394a72f0fe4247539581a200aa9c9c357073120ce3b98832a723187c2aa45298f4a216c294538f832a082a102c2050ce94dbe229936ea71b213c40b538b8d7e133a9c4c6e3052d4c963259324a6ef11949bb53878ece18bc3d15385889a1c6c85953838c9615bc33953818b0605829bfc2a11f6d4df61478111065d4dee43388d6a6f341d43d153778c724c5a9bac0e1045a0c0c17e817f26e14dce17e93718d7a09da9b7c3771092238c3d1536d8dea1d329b5c4590c661c543d2536983020e629b3c7d30e954cbe22e833b265d4d962bf85dca6c71d7c1cc536184fa0ec29afc6490c0219d29aecfa30aa94d6e0c48398a6b31bd43cb535780f200aa9aac71b0f3d4c3622183610d0e4c3233cc5750cf14d4e2b19078a6a3117499b4e8d823e3a329a7c8e7269b223c32c534b8c9a42529a4c71d217e4d1e8e382d6a653121499453458bd619829a1c6e509b94d0622e8341266d4cfe0b58226a67b43c41bb533ba0ea43da99cd1e523d14cde23e87bd09594cd68a48635264611f432587b7247747cc36f923aa66711f42555331867e4cbe23c84aca65b066c1d9532b86a22152991c64926454ca608988d8a64f180c992c6350ce94c8e2fe8674a6431b94270485b90b6239a98fc6c104e54c7647187d10f394c6e28e8624a6332394446852ca62f038411953158d764c4e17e82c50e4d4c46029905ca61f1ae43b7930d8d2a1c9a835c477081a41aa985c05104e14c2635b8272801318e400453078c7208ca982c07f225d4c0e23b84110955456e0648103047e456c40cc7f110314c0602f84f70daa025c43b84d6a5ff1adc97ec04704e941fe03b907ea24b1b54144484382b60d82216c0792249021e35180330fba1f6c89d88250112099c948844f0572)))) (q (q (ReplayFast.packedGroup 6 0xee6186842b0771552e08b954aab4309ac0c2839aab3f1efc8fe559d820611d4a6e555ba8ea06dcaad8298ab37120c10e9475036e110c7d282c300f20472accc85311d1565e73393dd1ded565613e8ef6ab27439484d559190762032ac7c11f2a1e399aac6d58327a1562e215830cab130b7c1cb5587a366003c8d855858ebe1e8aac1d07d01625422ac0c07d053155fe3299094aafb04b40f8557ba0fa02dca84550b88c2542c221557982f2062c0155577a0e208e2abac40907e22ca2ab9c40707e23172ab8cc9d092555be8388492aadb11bc204945f293155ae1cd92f10b5946de23191b6aad341c411f5567880e1024578556588da11bc5fa5563a8460922ab0c70705fd557e3df94d8aabb1464a84555b80f23e92aacc8a300f219f2aabc683245555560cd81eeaaa7110c162873aaaa310f4219844124fd553e5a281a715b9553621e8433072d552e08a802aaa9305d401550cf8492433c0e85547965234f40cc8c0ca9ef1efca7b554586b61d7265dc71d1975550e1ac802aaa83118449887d906b61a7a1d5c30d075608e2a9fd0e50f4954f631f8234aa771d7c1ce54e18ef65382a9cc443056e0b6aa9bc3312a5a0cd2a9ac5170a320b2a93fc7d924fe110aa99c34f087a0ec413d8338aa6311bc2358c0caa5f01348e0552388da548a907c079241d54b603c91feaa5708cc24b804b236154a6a649527993a1252a92ce6518ce339469593dd2131548e2358cdaaa4304b4721551f88860de417e551d86b6110aa8dc76d0d89546634386830efd545ea60839caa2b047ca878e78aa27110c3ec82c50d3d53be23094eeaa1f543c67b551198ea0be45b7550f820630a2a86c2c30239542e1619509849241f403b811ca58b11841bc92c4aa0f00840e85505a8ee47f2a81c5771ec154060378fa4a9ff1c6c7be54fd9baa3bd4a7dc073052924b616084611b0224b417e430f88560c3aa7cc195076553de1a68f1ea9eb02dc16554f3a3fa51dc07c54f184d60c02a77c2ff29db0de422154eb8ca612243dd54e98e3a3c5aa73c18f0469539639c869ea9c70de418254e18eee1a7aa55c63d2955537e2038c52a5a30b1496854dd8c8e08faa6dc46501da0c0aa6cc34b1e3d535e39b92d0914b11349da88a511d2109c4338492a9ab120422154d3832a0832a68c2c50e254a8e02692a2a197118c86554cf834e191c11e54cd8e36158c85393cca99711840c780ed04694f3638d93cca99318cca0354c7a17e18cc8729406a98b101424a54c38e3a3df2a60c43d060952fe1bf8304a97b0c0418282c1069552ee1a78398a927118c24b515b88ea456a977c56925dd4d2622c9348a73f52a49cf53b38e3a4eca1dbc4eb076d50e601e94929053019441454278436509aa16c44d285907ae27b81ea807300e4a1c523180ce48c2a45c47b292936b6356948a9b5336a46d644d580c213529edc48327b54fe62bf93f88477191c11d53bf88024efa9b4c46326d14cfe228933e800300bc000528d8a1a4a3296dc05f25b53bbe0ae8eee8b9f013c2e751698be645a21aac25506a90afe12982be8f87094c3e147c784a61f1a28ac4b70a2952e622a9430a4f3116493c547180ea51c2a5bc14328d54b4e02092d2a24b01b4892531788ca4c5a865c63d2195174625e85d0a16711ec46c500b889a42ca407c80f22dd402680587810f121e1c804424b843a092aa5ac45f046109e635e8278a38b01548e254b388f6505aa58c6290abe197aa18c631286152be32694ad8c0619d2a55c497046602c488e418d831a08d29b1c4590c662a5483a822726c6426a8ebc64b23ad0be631882f8a95303849e854a78c8a17ac0d385c10cc6182416e54a581c64ffaa51c357036e103ca3a8fa5065a52863df80f8a93f190c316865ca93b102424a5135a26a08f2a4dc463046122ee05680371175526632381990479525e2f68660a92b0d042565475836e12041eb535786620cd40589356a4f318cc114525b8c7e08ca17cc0c7045109e602682f904f1151e29b85470c490ede01a86a1076e51d404b43b78d9600d435085f124f2496a1dac3b7084a0ed214ec29d0491524e1b88170a523017c9485491a20e4a4aa47c5f90bee17c46aa548d9ade049c6b9548b86e2099a954c2cd011136be03b81228d5f36146c584e91b0d178e35780410bc536ae0cb8d789b5336a46d784eb1b55178e2f183712551522603d90f8a097007c82554878d4245f2a40d1130f4950ce370873a9b27364c6c0443f809a10fa6d0c05124ad364e6c98d8e9b3701e4a404d639b4235ac6b182a71ac935866cd8d611ac60a7c6b24da78d6247546cfd0ed0f7536766cf94871ad535ee6bd8d5e9b2752246d38d9d0d7a0bbc3818d8d05520ac46be8d83241e50cc6cb87811b2536766ce8da6a913369c00792571b39521637183212415369e1c18d5e9b47360c1588d8c9b4352146d34d9d8e0635ea6cdcd9d05560a946cd4d9d9b420a846ce4d7b9af60abc6c64d9fa912368c1508d9ea9130aa41578d9a9b4f369c1548da0a90f358c1518d60a90b0ac41528da29b5b36b46db5483837e0832a40c221043a0c7c08c547d83ea028221fc6bd05f209d21c1d47d070648246be43838706360c14f843ea8ff51fc15682a71b3551fe6ce82a31b4151f61c18d831b1a0ab421fcd7b28f236021c1c43f040e51fca3e920f2412) (ReplayFast.packedGroup 6 0xd2c2528d99094a3c249628d719de60a8c6b6c7031eed31d631e94ca8b470c341348461024a319c2528d99258a54542cec67d23fa167432980770491167607c86df23550ea66ba8d6d024e35c2186d60d0b3a0ea4186835704b2118409284ab0b460f6c37387a90532007c0398c75072e481c8e94c7586ae118413682df05de538438984428b470d5c230807d07aa450c46482990f76187422182df0b464a7c8e948419b46357a2d1c69106ae11842d191d304d60b7c91084428b4711840fa839505be515422143278dce01e414c430d86ae049462385a329462f5423a827b08c2366c22182b705c60c9c1868e7310821c6c9b18c7520ce2dba2d1c653049241f41ea88bf29d50ea62ce827b27ce4f7414a807d0b460ea414b86dd29f63aa4a878dc1056239c21d4d4a318ba565c72f83a91ced168e189859dac1a11840928f672c2a5874255835707ae0f643d587a90ef616740dd81b10b4626d44db95bb0dea08846c6802b0dfa1accad0459d86ae0f643be877b07ae53642ce96031ac1168e1ab83d708c206ec0d8961f2b76110c72582df2a9a168c1ca561f844235f46c88119061635cab0ed61506ae0f5c0ca8f6708c2311ca518bd508ea08e440a936316de086c17894e6ac2f01bcb0b80a0ac371bf48b686d90f6958660b18394ac2b31e47b396151a75585e0088118ac2b0fd4754560f8bfe0832ad9d5b305560a9476d55b39ba60a7c6e85261a4c20a9c1528de0a4c33c041588dd29ecf5834092821d24c20d5c1eb9475039253642cec46106ae56141ec84ab0ef61ea43ec844305be0b8c1ca83970b3a3d9c84791d29ecf2bc44c48c7b29c217c43598f651ece1cf47b15261ac1a498463c8d3b29663fa467c83f50dea1dcc79892131e51498609295b31626311c66d808b07e649846eb55b3ac1e31e47f48b290116102c6eb4fe984fa3fa2a88c4590446544487295b2ac270d6422156118a2614b28d5d20b2355583e0929261a4c2536403883590142074400886512a114986122806f24c15836092834aa9b3118403894d90141582e1568edaa53f118494f94d984d65362b04c46104d6062c1ca4d9b9b3635cab03c7310f71581603881d0a143116485056039ac609b437e56019b0242eaaddc461088656ec0c2919cabff004c0e855fd866a0cbc37195fb80e647fa7f4c3f51ded3f9e7f48fe50e7a3f9a134c48b04d1577624395dcabf31184a9e80ed07160bf2afbc4851261539e31e94e6abeb0d3c1ca55f3a7ce443c14a807d0bc157c60818134abdf37dc1518e3aabdb065c75e553ba172426c0b1953aab4f0c3421583aea9b301141ca4269a9b2569c13455758f7e3c7a134c26908365364ad382692aea1efc79955eb887a0e72a6cc7bf024a5362af4c44d0f45579e3be87baaa2b0494a8a55e58886194cabd47138c461c4aaf1c1890735530623094c1072957862079482abbf1ce426f55dd8e721cdcaa055db8ac6356aaecc73f0265575e379879cabab55c417c55d3917e3e92ae8c64720e5573e241840f2ab70d5c0db947507b61b9caad54f9869e53e2ae6c4870e720cc4ae5c6e729d55726092834cab73121c3298e4b0d3e552c39c8338ab1f15dc8dc8f24aab302fc18255318dea3c52399c4890627194caac42bd857a1ccc1895451820641ca8aec43906093aa6092958e85ab112c17c4269824a0b541b187bf1e3e0d3423082cd06960b0418483e3092a21744258d990e06103c0c4848708864b141a7837d06b64574a988d3b1d523ddc7798f850f0200f435183b1076609a436682a300d25142acdc27d0565528e623810317a94da624486532b19328e0ff824885ab049416a9369069a04942bc92992b590b569b48125069a0494651936905aa15e4adc959b2946531c5ad559b889a11bcacd55b9996a15a478855b18ad21c743a6c6f30e99328e09293692b6215e42268ca32b9211ac249885f152a53242b495b916dd5726a638ba49947328c61c85692b71571e309861f0aad57160c483592b6956c62268d332b6211acab855c1880e1252adcc3ed1e4956de12e9542ab674f3463a55ada3723c429fbc7a521ca49e29b4c2d52b4e1efc9b4515d8ca6121c3df93f723fa1ce4192915d0efd428683a8a9508c218cc9b192790f4a10f405f90a0ab0b0b1422143ab843241bc84083ab10a90c1e0da8306aae701bc0525369aae63cca16ad5852b5a0d5c9ed8483089a55fcab2849310ba217c837883920ea56cc10d846303024da422183950ebe0adc12f87a30c4e181c11a80bf2b6e0b5411f8103191556de4508be6ab67217c54a95b92b6d56b686595852b5956be38e82b905ad56b6a91844d2b37124c42f8a952b65561609295c12b36543c092959b06ae4f6cab28461089a124c42e885f20de41d49b195af03024da4ad69584ab5f56bc5c6553d81da54f2850c7152141570eab890b8ab8304943df834b2ae63f3aadfc85f092556f624480fb0cf956ee2308443072a09ac8ce55b990ba217c8378a952b71566e23083572b3556e6adc95af2b3a532466055b997ce53245ad55b7991653245c655b5835e4e02ad9ccbf29922efaad8cbb5299232d2ad7cb5b2b3a2f029d0c213274208328edc5ff0afe476aad6c6270c0e18bc11a823f01da3092ad5c475047d56a683a87a4ab4f42ec3df8d98ab4b087c1ac8930ab4718cc22c9593044d)) (q (ReplayFast.packedGroup 6 0xc4618a842706215986265962aacbf5924861565d8802102c58f565b952a41d485c836f21351fa63f482beacb30dc484d50e388b218cc54a907521c5595e14990e52799533e23994ceacab1a0c3b750e3a4f2438c3d25653a7ce4e243dd5651835e0d828d9c0c52366532280bc2af202d4a9602a92a4a71b069c32383b3271a08f2b27c06f0239593615b8854ac97592c68283f91a55592e1f383ed1a1d12a623c833b09515926473905f267d591e009801b01415916319936eac870c0c17f9641809a4ae28afd15f1e5158fe30d8550ac7b01340258394ac770d34721563982563752b1bc44905ad539639b94e4abff58bcaff80f2ac6b112416d5633873201441cb5631866a0cc403c919eac5f006400780f2ac4f39fc2429627095958b62668191222d58ae31d85570c3e16bab13c32501f149862319626824356cc0909260ac5356b40238394ac4f060497993d084d3432c13494c7177d58963968f7cac4718242e05621858e035c7d0448d88d61232b0fc2d10f415876b0d96198d6e1acc1cd56158336065c615560d82c608d240cc8190471580e34a868d0efd57e635c872890a7214c46b43298f520ca2af7c25b04b20cc2af6c4570e3a22848e387a0aba7193c3dd55bb88c6539c0c792f2ab5b0e54a51827486530ca41ec55978d621bf4ac9c68d0e51559e0e281c1005554eea88953580fa0cbaa92c04b009a0e6aa88c335065e543e37191feaa1b0d24aba513f825a3d826e9c63b227d37466f08dd305463742a85c4892b055406007811ca5cb02dc97254fd9cbe028aa6cca95280d4cb63b9932ca9ab161c31254cb8892124a501c8170bb207ba4ffc9ff140600aa979d4a325e60e52a51c3950d820e62a2ac35729a94ea6a9a84428507564416d428185060a049d4545380ee072a0f9c40b011607ca406c2b9018a20329fbc65104994eae8568492a6ff42b484d52e98a424b4a957c47b20f9153e31d854e84d309a465f529f881607c2942c65103920932406d4c9101a20ec4505221ab2653226ffc47b210537ee1568fb69bd737ec6f582ad1bfd481e2d1928507b546d630885a8a367203441d82d8a35749846eb8ef705523ca28d1c6d728a546062ea87baa26b191c89a4f89a366003c8d14c17982e3e549bf8e0e982f305c15482af1f11457e1518ef6a1f3097cb0c50b180de01cc19750998aee3c427b3c1bb275537b6ab38c6708162cca672ce111f720a847cc4c179bda0a8c6fc4b2987ea102c5944989820624b613e83f52b2d1f1e13e95968527116417c426984d20a4c23e8d4a8cfb116485c430d8f8e1f12149c2691a9619f418682c106760a4cafc8125062715dcad64293982e19f4189830d067604944c486e30526452c8cf892c93130c3419d81250cfa103418982c123fe54dc00f89891b02577260bc30d06260cec10e82c12b9a42ec974952d00fa3e92463c4eb1c490c4e189830d06760c34160832f21de118409287370e72231c00f8c79182e09b48bc921105fd305e6c095409313003c00c846104da0bfc17e872501e1231e1608461023643e48cf802505fa09b4aee43138cfa0c34160833b065e045408b821d21de1184ae695a512621f64a778379242245e44c4831313ae00aa33ec8070619168e1ab83d686270b04230898916de5774a88826d0e4a0bfa186c269061a168c33e8c17118e168c33e925f06260f14ae994ea982f09ec209840d29f60a549ee807d062646d4a7e8e652946040c0458adc918f33946338c170206118409295251b0239941ab840f08862ccc8c088c68cfb0c3433e8f1e9cbf01c4a80467d8cfa1efa701c4592a7514b62b1852c9b47116431993f68cfb168c186867d1b4610342098e5f240e380c0378e652946040c84c8c0c9cbf01c403b90b09b4711842068413024a46ac72f8da305fa0c048af8f67240f336c58995ed17e93d9e7548e6523aa45e4a514da3824a46cc6d18f67236b311c66d8b1317ea022c0cb8dc89cbf104c20691ab024a09ac0508e5f1c07380c5788c5d2bda2f528d5c12523ca072c0508021023242c672f8f679c06528c732467d8cfa194c6cf4e03a132231c5944d9f849201dc83e467da19619f24ebc4610316039c11649b78142368c022822c8cfb0c3423081250cfa26dc1228d9f2a1a0bf24dbc67d13ae087418685a3081a26dc230841307c604947b387d9088642c40098e02a1630b0c230919d284605641ce875f1dea375474c8edd05422bc462e8b6f18f6079c858909a9ecf118409280a11b46004c17e8e0383a21944abd467d93ae087418685a3081a26dc230826b0716110c8ce867d02c21864124467d9c0619f2754cef51cca0c2c78c4e5f988e231c5894e03848604944eb821d2a15275e18685a3081a11842098125087a0d641bc82fd13ae367e8da824493af04940e886512b0526de4db89d7213226224f5d16d1b3d1b7621e82fc8b4709a418685a308c2129c67289eb024a319c7858d811c060d5c22186dd07b61b9c14c8079282a39940818c168dbb3c2c701835700fa0a6436e8f15055a0ac476e8dd504d64abca6c4e0384f60a5ca7e86dd05623c522d1c461094e168c6724da38086028a2d1c461094e27ac0928c6721323c2c6c08ef51a560a941ab83d71baa01c4a6c81b12b750c3618685a32c1a497c20684a527121ed26cdd5ef1c05168e2d1830d024a) (q (ReplayFast.packedGroup 6 0x4ac2b8bc5f317095c562f98b668b4706fc2d15713a76a2912705ce0b054a3ed2359c6b30d6e0e5ab88c4632b6e0e641cb82572af15c3e2d485ab0eda133ab86c44d28695c2e0ca82dc853b1b9c8d7829cae1344f41cd5707818e2d22b1ed63d01ed5c162f98d42ae072f74a5c8b5081bf037c015570186ae5bfe24183d69d070d6474156fd8d7a4bf2958c359256153b60658b46950729eca678a82a4bf497ca76841aadef0e2cb7b51a19eae3d743c78f24a2bf1dac8d04595a2be3b7a1c9d2f10b520e4c2d341198022003c08c458b8b2a162ab73d4eb09121394124551388c2544aaa4c04b2a9158e654a94b8a06340c481d84f91c5953b624187baa2270f8c2484bc9adce101c1f88bc89f7f061402b4fbb8c8a444a6e0cdc11f7639240938ddc905302b415188289f7704a40958dbe9f5701d495f4e3d902608f26e0ce6d1c7a04b46e04f9b9cca58e478842dd8c8a0b7411e4f8f819203145aa4f8da9c21eea7c5c38529d938561ab90e89bfb326c5499413173937be105838b042137ae6fe8e151bde0a8c1578dea9c2b37f415882a71bd537be6f782a91f1537f66fe8e15053e0aac6f54e159f760a8470a4dfd9f363e3c1528df29be33eac6f882a3055e37f26f8cdf105523e327d5cfab1c660a847df56fb8bee17cc57455eb8baa0922a90c43d08660e72702cf112a4237526fcce051f663edc1588df89c0b57ac70782a71c0957ae15482a51f95469e35b86b3234e0c0417f804b2bd55be614f8edcadef44f41c685acadeb118c10d95438fb2550c22156f3987a1be466e56f1a15a12529d5c44d275657a2b77c0e324b55bb683a93b4add7197c409823eadd311d4a1b56e797960fd4601536188e24d82b72c5eb16015026322846f28115b8e4478660adc317dc3cd56df87e2287a2dec6430b795b761fb8a92aa0f0064a8356db8c7a4c5ab6cc55d0e995b5ea5c8c9d299550c6065871f2861525623e845d2929588eb1190f6adab0c0c0289370ada701f42ee56b9a5e24f0c8e88552ad0f1044055565d84c23e62b25c71f01960b62a2ec459152a41d493c945d017e5a1ab24c5f10332280ca4c56458ece5912b23c6332c9242fab0ac1bb051e0f727e7c4071f9d58168e8930b04590eee22183bb065d551e13096d4879b0f348985219a432551aaa7c6b121e54a46948918d25191b06360876eaa2b1dbc3419138a7f318f49fc55018c7a08ca825d69120961a7aa29c3cf088548ae9159452a4335854aa74f8581ce05fc11643cf879e5b4a090c1211e3d35c600895008eab07ec124411b8022003c08d459dac8e58121dfc04701410486092859d024231e41a58269082a0e8424396b905820c241f18d99077e1ed47c387310e720c8419287371e1239e43698d4b00ca0a3424a882710c6441c3e98d711de60bac17684431cae1d540948f850f021d2a6b8c2a31eee1d2c3a391d90ad24ba47a243bf878e0efc784844305d635c22ced6b90b3a0b7c19d845d2c96545423e82691b32110c3ac8361002609dc34186850efe51dc90c564bad72167416f81210676117423e8d9908860efca8ad1fd2a2948ae010801b02311676b5c859d0676545236bc6d72455167619d845d08fa04942ce412198f25ae4b6b82eb05da0b7c99981250696121c12b82691b32110c799964b2cba0d74b6c87b70f6a186c39c8321064a04841ee80bd008e06ec015868904ed5b663bd83cd02423c2402382a704ee1adc7bb56d798f23ccc77982ad1ad9512e14f8ee4a097412c01281188eab095c3aa92e10d82512ab6ac6f51dd15b4e0ae96d18eb20d829c6c47327195ae61348d21197e5ae463c430f84fa0fd41879360ad9f0a54a7d807d04115b3610b821916b55ab631f817f2d595b2e856918aad931d9cb63d0ff017e57b2b62c8dd217d558e3289562aa7b1194a9e56c3811e0ad2b60c6f529995afe20a8f32ab2b0aa47dc418d8c7a1194073818c87cf0f9caca56bda63e4f0c8e891c52d774c2cb1556b984c209a477993c3298554e605f9538ad6f098476e5475a8ea0c7ca0c56a38e3a5a8ab5ac44706ed5ace38e900aad631b343688746ad5f097c1b956ad81d208bab55c2f506915aa622687a4ad4f383470784f51c115a962aa955d8c365572b51c7670f411e9e22987a6ad4341d49e6569fa0ea0d9e3d08839106a0d9c16b4cbb8e3632eab3cc3fb2a4e4cfa427c35108d6123442783b0acb31144b3c50b9acb242e2b4ec3fd09295a6e28b9476ad3318ec2bc8554ad2f0bf438386bd0e4d5a5678b8f190e7a3c52b49c6f31ead5a46011801d02315a3e39a86ed0e955a36010801b02395a2e041820aad1318ec31285390b5d5a1e38a8300a65711c499555558be25552b42c77d23dd595e22c9656ab231d6c2c383609a5734acac88d0e9a570ff41f58d2aad070d441ba4e5b9c22396c0968fe2abab112caea568188a64f32b3fc3fb24ba4cfa1edc35d07b5597e319965eacfb3c7cb3dc0f9064a39faaf3c4832bcd56461f88d04a50b12049425431a76e5644a184329887a0ca2ad4d15520e6217c30395a8acf3437442f967787fa1242b2dc4592cb559d61928348ace7160c2c08360ace3110c972c32b25c959be79786b91e5559b607c91fd2cd74164a3b51198e3a3c5c78d86b98d724462b34c6bd0629599e16087d505fe599602696638d6e09da18ac04704ed) (ReplayFast.packedGroup 6 0x5eac7a546af8c9a18e433a46ab8c22125a348c13906011a2625e8f490d221a2438084bb1ec613ac79c469ba04213dc286850320451a5e32786248cdb13a427a8e208993140471444c19e723d242768dde897f19142398e3c84070d042534017802e253a012c48520f9007e00b801f0c72253a00fc017003e0094bd340298c725e9a012c21b1291007e25e84bb003d005e25e84bb13ea005c00fc01f004a1abc6c384e72f49009601284bf098200a410186670cda1892101c4bd2f563b02014c4bf098219a43378624804b007c25e8f532f7a13a4bd28f6c803f511c25e84bb1e8a3cd46c284ef2f5e3ce200bc9f5097a12ecbdf97ab004a3cd479d84f909ea376479c80290cc222ac83a909b002e081c3c78f20802f007c00b80a68053009425d84bd1e6a27d4bdf97ab1e7613e46ec8f370052243c0a58f0c8053009425d84bd1e6a27d4bd58f3b09ea3ce427c8dd904460d8c0148e9d02d613244a082071e4100a601480170406064a264c3630d121a6c25d836f0ede3d02012c9f52f7e5eac00f8f4f09da13a42758f571ec63784a1d8f29004a02fc0a3927924722a544088ea3115623a4330909b06de243a012c9f51e9e13acbdf97ab09d23d8c2768de128763ca4014801f002e0094726803b0d2e1aac91c92c101463a8c76381d702ae13244558661121e27fc1b197b68993596c43884c88d5727d4bdf97ab1e9e13ac2768de11eae052c78a44c9a0ea426c35584c88d2f1a5c344851f0a4e1c9c7b7543b803e005cbc84f4f93ea5eac25e801f002e3d2c28285011bb63d247a797911e453d3e4fa84bd2f563d2c7a985011e9212eca1d84bf1e9e162c3c487ab1ea13d3e25e97ab1e961e3c7a757bf93ea5eac25e84bb2f7e3cd42788f3aaf7f139c27e8f4aaf7b12f425d8f4509ce3d4a463c505118d5eee1fe9434af7313ec2748e24af6f1a2434d876f097e12ec260863b0b5e155c0b1871521cb439433e573fae7e52e2bdac25304aa20d2bbec4752ef95e96bd28d892f5e3d82bd8c33f20d5511ebd89447097619a43378d851c955ece0b1867caf6312ec79b57af8cda199c72557ad88b24f324e5c45b0959243e487826913953cf62928f3caf571a4434486fca1cb4394a3057a98ebe058cad157a78c96392abd2c6711b3219943358e4aaf3f1c54b15544789763d12932c61f0a9d0f061e092648e171c1c3858334a5ab1a0ca23524580e649128c6c05b0256142c04a4e7d904a45ec73e828aa2d70184019916a90ef00c41528877231a4b528dac57f236a4d928bec4570e3a18ac3d246a78d4e45f2760d79f1ec63d542788f488b6b16d476085b91ea116d62db85b51d955e8e2d4938b0b555e862af8d4ca2e3055c8b8579faf3e3d5c27a8f46af3f141c2778f4aaf3b18d4339579b9fb20ab47e35799911e1972bcbc6f50de631babcac2150ce9430622c90c0af27466c9255791840e029aa3ec07128f95e3e0a58faaaf1b02b4066406780ce22ca96ac06125a945f601d917ca5ab079404b519b80a24b5243bc2a5233520b6416828c89a721dc269520d8d421414906578b82b207e40e85789805e04b404a517d8a4e45f2971c50525c55e1e2e99304a57f01cc95f57858cd64b7abc1c6bf20f55e062af871b29015dfe22f822c86ff0dfc42152678c76499c2d74edb9ba20abc1548edaaefb15ac0819776aef711bc3229150aef3115c38e9480aeef191431596ea9f1b11fc7c6577587e21232bb9c64d08f60922b20c38d2c81554e23089312aa516c603880450b615dc60718552a8d300cca34576f85da4bc29e4c47927915db676f8ef70542375abb5d57120ad5da622f9500a8df5ce4a3757678c76169a821c5650ad62a92801cee520860db4801576594ae023456f576381ca0d0418057618bee1982ab1c47b2ac5203e223871d101d5d7e0cb847305b941ee31a85fd20f5538e230843d29c550be31986592202426a927d42f249e1c9abaec6f507ea1e729adc357081e4d6abadc4850ca639fc12481af2a955d66226871d218a532ababc7d3115d5d56248914d0cc15d4e3818f56acef111cb3b57518c8617ac32e52eb852e0a5434192eaabdf09c4139800f0d0647fa1dbc061076d07ae01981eaab6b05dcada54d78592535aa57c635295d36b601e8daca9171174a45542588a25092947c03d251d021e1548086a6af57bc9ab537588ca4dd2a53c773294d52063159480a22301fc888525d88964972b9dc5d32e755d3e81090311c3f387c27e8e32adcb17dcb72574d8bee2b2aba5c4570f455d2622a8228ae8f09ac7df574583620582ba1c019001e03daba0d4b91935497692e8228a56305d495856e982065ba2b9fd0e527695cf62379498a0db4d8c93c843d20d91d761ad876b0eb94626237918895072a0c52355ab820656aab9dc07f22295ce600c800f01dd38f671e865eae6f449c2ed571ba042387cb8d8e32ae6b187c30a9709ae1216bab99c61f0c2a16aab98c6612e5f453424a572d8042004c079572b8a4e3922b8ec2572e39466622d9198ae5302dc2215727887a0d5ca9b435980260d640be95aca9cf118ca734e838b063a0ab92cdd51e2a0aa477a515f86b6457a812c5052049515610e9454ae474d8c4555721a3a65beab8fc44b04514086810902b09da40dab8ec25b05fd5c6e2758e26a04313e42829020ae33504c5a852b18b0e))))) (q (q (q (ReplayFast.packedGroup 6 0x61ac4ce976d024a2444208834c922303240928015003a02844a3841d08ee127c488808b1abe1f62488c0bf122243fc4994947818a02fcc33840d30ca61a44a3586d88ee127c3ec586b84b23bd412b8edd002a007415080a51ba956ce0928015003a095c12c80a52b655be612c82572df23bd2bb6c12504b2005400e8257014a5db2c32c48b30ce049400a801d01426192c34c125003a118c9e889b730c9619e05f825904ae020c04595b32eda103c488891b08c608cc064863f126561961a68dd4aa5325cc06289429b7f008c00e801504b65bd409280ef04b2095c7228e3f1c82103c0508dbf054225cca94894292232444062891a866b11fc160833504361194221835d06be602c06a80e700553b56aa58e7e9d5715945534e938e3a1c6c5394e138ad6289a6e5c55f167537166e28dcb1daa07947494dc59c2637140ef8eaa9c27076c0ec8e12a3270cd48c9832eb0c70064a885861826a1fcc32f57b99b02110aba7c69b2e9e5ee470dc66d1c3503c646589728033006400780f0a113069c1f5877308e64222a2fd45f0479613600c800f3099617e0c4907ab0bb0d5c2078398b0b718c4063925cb0b31934c115857890a2362c2ac5670cc1614e31485612ef561460cc85ed05b9613e2428113048943ee32990fab06b1214c1a584d8c9a0c1c0878246b0971fcc09a58498bda1972c23c6fd1bd5005e0858016b08b41f46cf94aab0871de43ba869ea18b11348628492b0170b04c05584185825fdc19e980b865e1f54c0582fcb07f192c3de847d0f6d60f60b18a950cf951262d594490b4d60ee8378662b073193c3d95837888e18ccb3f58358c9a236400b82489407280c11e53d988121134be550d7952a41d486b867ca11718e49ec42f780660a8402f908b05150b9e17382f7088560ce058804b002d60c683e982f885e08cac16d2f12dfa154ab30c0df2cc160ae1cd92f12c55501ea939406b0531074785581983b26062c13c07b225d6096bbb841f290122ee33e88bb24f149be324926eb04718dc2b78676b0431b8c19083c1052d607e70a877ea0ff1c2405a851c9fbf14cc7ef4017802e41fa7c6c0171f195d6e00b975aaac7005cab15711802e5c42a89c0172a2556de00b95b6aa87005caa156f5802e5bd2aa4c0172a9155e600b9578aacf005cab34307802e0c1aa72c01729c9552e00b954aabbb005caee5541802e550293fc01724fd554600b9550a9c3005ca7054ab802e52aa9abc01726ad464e00b9192a847005ca11511b802e446a88ec01722394e5600b9394a73f005c9cf519d802e467234fc0170d3d00ae00b802a810f017c0439468af2712bcbc952f5828255ca095c12b11bd21b643692f4b03b60746ed84e91bb1607628184f71e69606e0a880a2b03300cc02e8096b02f4c842ee58158e3a1c6c64958138d621ca2b9dc073248d51a602f9468a3f705148fd46e98dd25ceaa3ec04528f955c6237844b0c5a55c4114581187f65f2ac07c57f0bfa169ac06c56b22a1574e23e95d2a46310f42198394989302b491840df802e034c06f48e1802e036c4704ae79d7e375c0ec8e9a95c7312457383fd15c5312620184091891602e00b86bd2325478e00991e2af431594bd0580987f21252c03c62d08de1914c02c44b229d600e2dd8f48a72f111c9cb580188965dd2a0cc11328315ffe20497318ad65cc2b97c4092e5e5d82bfec8ab2ff715ac33050c9a19222aabfcc113090a5fde160833d0669284622383fb092127d622691ce89771944012401f8c961eca00bc017003e284200bc65513ea005c3df84ba8053120c3dc40178052005abf3c4772fcd5fd62069000afe711e419d90eeafe33c1c7bf830b1ced5fbe07082fcafdb45f4bf5c8e7111e5d82bf4c8ab2ec15f9e20692cea9b322ac83a917c9f67366c15082af1f8537eea6c88aa9bef0ac41568df69197232c7d9829f1bf55f9687b85eb269d1ed623e87b4afc717dc32e57e188be47c276cc4f10a16386a6e6cdcd09e63b627d9cfb305463f2abefc411100d5f7607d9436a517116c945402582260092bedca952e91392e29185211c9d1a26237908c80531a24014821b0c7a52d4725864f0c095f668338576afaf1efc7b057d588ba0cec99b572b9e6e5cac7ac543188aa50c2378c33b0de15f4e22f84a68d131a244fa57d188de112c24957cf822639fabe6c44d27995f2eb9e907128695f26316844b2ef512f6315844d2ef512ee25d84bd1e89410e2af9042af8f13e470e57c587de3afa8a6d14d092158e6b1c88aaa6774cec45557c38c5a229abe0c63b0b5d5efe2418653049247f41e480aaaf7b1034255481390265d82bdbc47d08855ebe37a904caf5718ec0c485aeaf4f1d9c78d567186c259c2bd2c0e329cd5e462bb8f58ad4315dc7ae534985724d22945c40d2515511e22d8f4ea8771ceca7553ed8912505a9c6c63f27d94bb67918dd709f23ca2960c4ed1bc11b4e1a883eb0ee64e32146c6d3051943ee2449508a15711348555021ad4222aa7a7c357081a0e627a0c357081a11dc1eb44bd897a3d4cbd584eb1eed3a76a5c91030cc138f637a96e093ff56ccbb64029843600a24a7c33b21f525263de93d8928316d4762490f8c921772438c47b25d91c0620991988de311e437846898d1221c427a870109765eac79d48718e0212f425d8f348e031a242748501097a) (ReplayFast.packedGroup 6 0x617c3af892188964dfa48dc469282e257248ac68b0d3a1dbc300864920f607dc72993648b470f5c2d186010d161a743b786930dfa1c122d1c25907ae61fc21785a3282e25744a5825711df18cc2258493307a4eaa1ebc3d711de252a481c9af12ce040c48148ef91de245448d846f08d62484b78946092431c74bb6934b12a5246e31997591339245647786330896096c12b891526fe49748608767017e1c544ca8304922b23bc319844b08de24544ae849510be41d4c4287a2922b11b423584690d261a2c34e825d043a4d2c73f95130efe26a43b78dab29d60c9478d48ef87c618cc1f8840707fa23bc48a897508da5d62477c8ef122b25cc4bb88fb88c25ea2477c633122a18ccbac94c708de23bc9a588fa922b4ca44a888ed88de5d621ebc94b0c662454c33894707ae0ff449184611236621ca63846d11da4ca449043d7928e252c48a98670c66122c4d083d708c2246c494940711d92686b78909a928f252c48a98672cbe251c4cac461138d251e4a589150812122c494849510be2a5493c834d0d261a2c12c8015003a095c37e80a1182e54a4479492989121a4c34e9329310247dc3bf83c9068a3c2a48ac027003a07342458995122a0f8c4a38928922b18cc225891511d21e8c4cc83d708de5f2cb3f89c8922b112c4338811286a19f448a816b12b126564ca867d02c626843af909b11d2219c24a8027003a0734319825907c65c04bd4895d08c21024c434995804e00740e6848b04b2204447494612a4e0f8cb8097a908c226524d0c257073649041f189a108de254cc44d6f1217d2686319844b310e124442f907513425f2cbac8952934342fc4d0524184ba095c9205887aeb2246ac1ec75f10be60f41cd4edb8ade3b6abd4c25d04ae0e5cbd48394b0ff097412b987eb10b1d7c12b934b13320624207839aa74b1a6401186350afe4e948ef588388c20c12c40c6990d264ca4a1d587f83120e52c3ec62b216f11341fe90b6b0f718acc3a9879a2025d42bb6c71d1321265638e8994adff5db47278e43adfe390ac3bc64522ad61d631595e8a6ff4dfc24858738be21dcc3cc5867843a619ac38d07527c52576237846b12b961be32285f730db18ac32e586b82c641eab7cc25904b61214b7c58698c564eaac33c4890fb161963b88796859f0b3c42a581d8baa18129bdc49126f61e6a4dcc565141924a649489b8932b265448d83ef132126e64dc89cd07f6249ab1dc4572f0156ae32295aa9fe70ae487e40f188fa03c26d5c767137126663b3895892231c7438d899881e358ec078825b003a009c12e8911082641ac22d891b1322110c10e8953039636aa488c0f104b60974bdc84a10d161a743b789111fe503c6349868b2c761bf412c825701e158ee38e963aadf3044c197563b9b021f64b1d96918d261a2c12c82570dfa45e2b1dc97308be116c222894312ee18ccb1d881111d21d9c3d3563b8c661a64345825704521ca4bb656359e2e1a643458728ab93096c12e845d2f714d7647288e91076219cb1a8427091d1306c0e84c0a52f1a4c3458259002a007412b80a50dfe374292dd3cd12cd3b6e31b935c9ba33b6c6e88f0105423ba271fc6930d16096412b8ef31e120a8c37f8f7686d73bcc799836b1c7d44ae34c868b20ce1194393971ca1d31c744a95085af9e1cec07c4e538d2600748944e3f86da568a4dfc4512cfd24a64df83e907ca24a24dfc92307de26fa6dfd867136135be00a802301de4a5c079498f861626c2499c85d0c0e44aa48cc62b2ea124463b3898e87af1d9c491422b933a244412d825d126608ac6b783d712f611dc221845b1ca50f5e488822b024a122cb1d422b926636fc09286930d16096400a825b003a1a7412e8257004603bc10d83d71dbe3c2c92d834308fe49fc1ec96f5045625dc74d8371237e3cba1ebc125002a008c077821b126636fc349868b04b6007434e825d04ae496c4bd8e3f1dba0f5c48c8e4108fe49fcb7a822b12ee0dac74c4919802a096c00e8023090206dcb7a891907f625da720c975024a39021ebc12504b209741eb8fff090225d4720d691210a254271fc015004603bc92d897b0686086c71f846307fa25da71fc47f0fb124ce6df8911024a00540118e3f01de086c720893306993906b7c8f0a9c7f096412b8e3f1c820a7c7224dbf92220494ae48d6f1b7e61acc36834c9b7f43a44ba847f12220f8cc32840d1b7e25eac32c9112b92394e4bb868b0d3a1dbc3b38e52ab93049434580150d3a008c077925b2b92118cc3289770ede1d9c1a68f1ab0cb049400a802301de496c1a6986aab93049400a802301de496c10d86930d161a7412e986530d657241a15865843643a4349868b0d3a09744ba95c988fe49fa92dc21b126543a64888125002a096c12e80230612496c077821b21d211dc22f8442a1d3049400a802312220c2492d80ef04360ae41f1825b04ba0d0cc358d7f12f6112423693f510ba215487482571dba08ac2318e9906ca25da92dcd6f1c8661b41a14911824a095c488986501925724a94925b12ea117c231834312f625dcb7f846d2015619e081896aab9311fcc32868b04b2096c12b95c92eda43cc19855c99222619406495c92a52117c92d5865922225cabb6cf172dff0b4c76e525b817e54a492d8982928f096412e96fe922356cc488493388ee117c3ec4911824a)) (q (ReplayFast.packedGroup 6 0x4b7c88a44e3a8863dec3818f7505463a9c01e81ad1b2e022440e882505120c24271873d1efd138e370873b09ba1a142e6976a89af081c053900500ea3d7c2788f5084cf3c7402a86c304ea365c13b92c524ae3dec3818f751f0e1cf43d88f7e835b1c0c7ba8f6b0a723cc427187031eea3c7426b8f510a723cc42e78f6b035a379c75380311b2a1a8c15786cf1e0e017c946928f0fba1f6c0ca913b104a082c133828b06c60e8420b84a51f0d1b3e3818f75035a379c15784d71ea214e47988ea71ed6079c286910504162ba2364c7411ebd173e36686c91e0e3dfc04088c88a731c0cbdd8f7489af3dac3818f752f6e1c0c7ba8ea71ed606b46f38f1d09ae138e778805525c2138a26bc3e300c21b2c26881e70a1a00c46ca86a3055e025c3ee87db1f0e44ec8bd84a504ce135c92a83630b6a4a3c78383c5082906b67b585391de2173c3678f511e3a1c0c7ba87931e6225f443e880110f21fdc7c384a51d4e00f402492ad1d9616d42f0815700d607740d68d4318da05c4151884e92fb1c0c7ba86cb009249549568eca8d9f14e43678ef09053447c78346cf8e063dd478e804900ea02942708125027e051488f86e11cee395478388291efd173e0248f1d0e063dd427a85071ea23d7c03a814b014914e638185391ee9152608e82412e5114e67b597b7095e138e3c68f82825b001c7c3409381263dfa095c4f3025504a673b92491ea21ad48b68f7f1ebe13bc0968e550252312491397f0825b3dfc2a5873f1ef5021e78e806f1bce0a8404384f3024a04eca3486cf1caa1f747bf913b064a47841328f7a810f021c7ba8f1d00de379c15085cf0066017c35a8d9714c225f40968e55009e02c42a484cf005614e42c186251df6138c7a8921d0fb6207404b97b31ed6166c36dc5991d4e36b47c145cf8d6a13cc36d8f50810f3c740438e55016204ec2e787431ef5021e07d8d95305e379c285812d0e82021ac17cf1d00df01bc09f929ab02316643c78f82b01f49b47bf57f5a42a3d42949c82110e64a4abf7c73d1ef55eee3c98f6aaf6f1e4c79857b383ce078475398331d9502d605a85351d75486e10d864f0afe486c9fc48d18c561d9c46890f6af53100c3b3931d27595e6e12382450c2260babb5c4cf1fc314f42988fe0ae4f004c00781d0ae0319c4302568588ae5bc43d2493388de42344999758a6ff5f3c9bf54298c8631da9bfd72717a211fc19e942905820cbc14796852e0236042218445066a5804627846f0ece0ff4c3e943526fe217c5b79075279a1e845b487150ade0c049528552ae4f11fc19e942905820cbc14796851b02110c22e8c62ae0311fc19e942905820cbc1479685272a087c221845d088a037406880e5017e0cd4b0097012e4e559c7d25727968e5b9c5e75701ae021c6c6385701ae02368c5b48b61279a23a443397baae0331845b296e78e36368ab51d79b1dc95a1623f843106ba0d7c9ca9840ab93193cae4556f889a55bab3fc44b10ba217c8378a950cc60774113484f888e213a194c48306514dd6a549374abff111cc0855f7843a57da336c4f70cd9231e27e88c6ab9306fcb42515b8c8a456a937c5fd24dd12a622e84a8ab7311dcbfa55af8c6a603a033c4f100cd554621c9550a0ff14ec83f52d18e464b42ab4c21d2b710a061288280875711c41d550cf9b3e433a1ddc47f07750c3e238830eaa6710dca9943b988e20ee2427c3e5109d42e622890b8aaab541caff5527886e5c9a9d6c44f2d454cb61fb932ca3ef0fdcaaa514d88ae56ba86fc6532dcd421632798430f6d3ffe0c1953c9f0311bca654f198f7e456200bd1f7002e39fa729d58327fd36ae8a6865c939f0d740d88ffe939b0fac9d649c984b60974bdb49b1a8ba217a4d4c4652fdd269e4d3823704b23c2418486990d260074011873b02463e041858e78934f0c2434c86930e7603e44b543a784b6366412e844304ae117c22d89a9128a269c24f836a8647121c4d841f7834e3b32013c3231f020c8c013849d1e31009e19182591e0a10bc00e8027090e122424187ad1efe27244e683a7075a3cb476481cb03ee125c31c87be939b0c8c234842f139a11342498f1910be41d49e689cf20ce5bbc1a449c98646120c24387bf04b23c141c389ab139a09f44bd43238f623c7c34c869306461cea4d4d5c901e1268634c86932109265686f8f069323112c23786452f92124c094956892cf1914ad5856b0fad257623c833b2b91251e6be8d7306163642494c44b2ed5249e2249450923722aca58491583fe106a47dc6990d16419c39345a388b218acbb5837127550f5e209987e861b17a4a4f427f84fa09fc186438787ae17f42d183d712960e1c47d891b04b2097449397a9122a095c4949889132124a6225846b091a60f49bf4927925210241f889269253096412e97a9122b10bc48a491b8b460f5c3458015004e1a7448d48fb8b460f5c3458015004e1a7448d838711f6252a48ac77d07b10e1e1eb83870ee2394c93743878b460f5c3458015004e1a7448d894b07ae24a42348915070e365c3ec492987c6112c248937f10be1d7c54a986b0cf9248e3af986a922b168c1eb894b0d160054013869d122a246e3b7819320f524561f1844b04ba095c3be838730ce2574248937f10be1d7c54a97b307390e1e1c3838920f5168e1eb894b0b460f8c48a840f1236) (q (ReplayFast.packedGroup 6 0x363a14dc68b0d320a6c19d872908fa242411587d91b32363c252871d2eda360c1fa8972853711f4484829b0d3a1a2c34c82370d26412c0818d7313910a6e34c868b04b2096c12b83a7094a0a6c4da862b0ad6191432f9779115622bc4c690750fe225d44ff8083026e02fc18287150e4e5184833894485371ef41d3428b8f7e3df213dc6930d161a7412e848724fd099e38e8d8f0fb1007612c8015003a095c4e483d701423582128c463030235bc9e841eb87fa42aa0d6c25b04ae04b62328304825718ac86240978afe17f42ef4093a5e2021e02885ac8103446c891406fa46a5cda033d38927ce1eca032c6f7011e144201cc26b2b6d00d61e883cb088500060008f430e063dd401a84eb09fa14147a88f5f1bce00e478e911f2f1e265201cc7031eea00047a180350a0a379c27e8f5f09d63d4401c8ef12f1e3c7201cc0651e6200d40008f430e063dd427e8f5f09d63d4401c85051bce01d42808f6b1e3a447c0a58f0724723a9c8b0881d104a4af404040658e063dd40008f43006a14146f384fd1ebe14047b58207200a3c72030c6ab0491017639380418a863f7a01cc7031eea1b3441440358e063dd40008f430082379c01a9107241900d60208de70e063dd40008f4310f200d415486ef1e0e447c26a8f50806b3c7441387dd0082379c0008f430e063dd435080351ed60edc3c687931ea23e0c7988f870b9e129401c92e310da075c0f08ea71d960e3c88284171e0e0e84145403980be017478391051d9500d63ee80011e8601046f380351f0e00e40eb809700be01740308f071d961ba47a840398fba00047a180411bce00d43818f750dda01947a880671efe1d047af86710c0a174c765805d00720252033c0011e8601046f380350e063dd497c8e7700b6463404a806f1ebd019643c80011e86010426a8de6808331ac0208f070e063dd40338ef1055a3c747988ee71efe01947b58207200a1b22032c0411e0e1c0c7ba80671de20ab479892451d4e3c747738f7f00ca3d4436580011e8600fc435917b24aa48f47658e7703f63bfa033c0411e0e3c7495f87031eea3b9c0a586c91efd0196414804180823bc40328f7b28f23c72032c0411de2011c3818f7500023d0c3a18f1d1ebe5e3c0a590051ea2029403291070d4e3954176962f2e724a64138406580da21e445940418e063dd40208f5100ca3dec39e980e80cb1c0c7ba82a31e3a01047a88075010e1c540328f6b0f263cc47c384a518be125422690ae80cb1c0c7ba82a31e3a01047a8807500ce021c7c1882704f6491c753812b1e62081c26390051cee0194096809282571c0c7ba80011e864a4c8b0408780023d0c3818f750f1a178c7b592471d4d019e00094911e85010678e80011e8601043818f750546019c7af814b2922209c8928309068e021c95440679e3a00047a180410e063dd415186a125de29840a2813f1caa39dc74091f500cd04a603b85492455024e7838f7f2fe24b32043c82110e64a74969406f8ce200e609285788003024c7ba80870002024c7ba859b1ed600e46f3812b1ea209ec03686d50b623b2c2da8f1d00de3a5c09497f1200a080426c8f3111020e94416412b8072379c92480931ee900e600080931eea166c01c8ef125ae3dac79885a50f223e0a01cc0931eea5fd40498f7500720a84043d2271e0d00e6000859b1ed613dc03084d1006600e476585b503c2134c04b403980723c1c00080931eea166c7b592011e6207ac0d640398002024c7ba859b1ed613dc095803300a6365c98086d51d96021c7af92d9288614c472a8f7b0b421aa413282d30072207417b916b03ae20941d08125024e449473b8309048648aa043c0330002024c7ba859b010e3daa095c00101263dd435a8053099d021e98086d51d9604ac73b8077010d07ae356803303d60db4155881e835b16947c14093800216947c180930f1a3daa049c59b00010206bc38eca800306b40008f310e0660447ba40019e3a1c0c7ba80010d96173c7a84001835a3c743818f751d4e365c1288f0700b2379c00080311de2015436192c9254e0a6c95182751ea201e403e8e5505be13e473b8ecb3042049c0ec809280033c741288f07035a01646f3808111923dfc3818f75055e000472a854b2fdd02063818f75055e3a9c0d6808100fa3d4476584f930321f7489d86ce80b3012410387ea8003000436d8f8280033c741288f07035a1c0c7ba8ea71b5a20743fe800109ae13e47a89105246a470c9118eca80033a9c6d688210fbe093c1288f071e3a01646f3981900023e1c76581d7094a4962128c25104ce3bc43818f750546138c02c8de7035a1ec472a86a300be1c0c7ba82a31d4e06b46d688210fbe51a4bc481251ebe4aec7c347b184a2099c77887031eea0a8c27180591bce017c0d68f1d1d4e1b6c7c18dad103a208441287df051251a418481251f0e1294b558f7b0e863d7c33892948db716640d640599d4e00f40d68f1d00921664263820724c6029c8fd897f1f0639dc76580591caa36b4056917089c7099c77881ad1e3a1c0c7ba84e309af379c02484d689c71c0c7ba82a304f63c7402f84f90a163d447af84e30022003c93586db103a2094144830925965fc236dc6db03591b3e6d686a38b323e0a271c1ad1e3a365ca218f7b09c60b341698e55113e15040a485cd8d0658bc73585930a73) (ReplayFast.packedGroup 6 0x13748978683001e133a355c5f90d55213e2ee86e5073d1366232906501aa125c07384d88d57049425984b5011a377c79c86ab1e91209634992e68d57012403a80a28a53209425984b70a5112c632386ab09625cf2416c6f30a1d20a624484d2904b15744f94529889a18bc29448218c7211948328549092d207e210932c8a531c6c294481b8c6a4692405c6f50116097c15a480186ae103c9ed47fda76a1c843efc8e5111a14ba3edca9505251f6643386888f67086425c84b70c1e206c11e47b1831e41ea37fc4092e191bbe10c84b9096e191c2f88837112e1aaa376c62f0e364312374c46f089a08fc837840923911b6e38a894e8da318dc8dd46cf889a086425c84b710ae217446e94350f2257a2364c77d0bc11b0e31789f88d5b1ef499146ab897212d40cc85be8d5319449b246a388b6465a350c75f2e951a7e169824c8d3b17dc5974395a9ce063c23195bb05ca0e5234cc86915c51a4e25b84b9106d1a2e22c94808c2f3c8479484eb1e45178e22690d087af13447d380bc876f0edc1eb45cf82e613422d8c64d06d609222d1c2c7017901460289662810310dc4054015802a02022a5c0152109005e00a80168a930054c194543802a6132271c0153085136600a983489af0054b304335802a0cd226ac0151da9134e00a984489a3005447040df802a037a263c0151f190f4600a975a87470054ab1438f802a55221c3c0152af10dae00a9566860f00541834367802a5392169c0152a950b4600a94e0850f0054ab4427b802a52aa133c01528ad096e00a942284b3005488d4257802a4472128c015272908ae00a939e825b005444940f1802a1a7a015c0150055009e3088248802b009c00a969081df1efc7f84027802a04b44bd8f1f004e04b44bd80ef11e603c4234846b050e0f42078c12d12f603c44b9838f20ce0daa078c12d12f61134249885d002a095c76e8d7f059a03c442a82d12c6903c607788f3045625e400a8259025a3bd41a883a312ee3c2c128841a81df04b44bd80ef002a096c12b96f901e225d42368267128626a44b982b9299635fc42f9075276a260cb7780e308c6390c1b3897684cf04b44bd80ef002a5be44ba846d044604b44bd801504ae18cc1c3838f130e25cca658edd0256217c16997da81e3005412d82570892112c4b989a9128503be4a8801504b6095c13389870c5609ec4bd80f101de117405f82ff0e2a368c4a1895d01c23904479427b88de09ea1e8c22b12f10e3e226801504ae4314249871510be5c74a2e8465128509ee226801504ae5d644b9912b1dba124c4a183d110bd099e00a86990d1604b44bd8387225625cc39494e8825b005412d825701e203bc22e912b05fe02fc4a187151b4503be00a825b04ae48cc0784023827e39fa00ac6930d16096412b80ef002a261437f838e802b03bc34c8693002a008c19f873b06821a2c09f8729025a09648288e8f131e3f12096c01500460d0434586990e5205140a580ef0d260cfc39d8911025a155430d9146825b005401183410c762442077c699002a008c1a0868b094a128c24e827b0e52099c096814b028a03bc3ec426784ce25ca096c68b0d26096412b984681df188c6c985551221008e4f184d11272008c0968387089a03bc237849310ba41bcb9e864b002a086c9d28a06825b04b4506425da2ae41c482a40238912619c10e84d1098e097401197cf00290976349868b0d3a09742329513070e252c4e3893f093f18ccb3c40238d321a4c39d80f90d161ca43df8653043a005434c8023070e127c73f44c7802a1a6434986552f9e131a268c4d309a2134c50684d3025b005426b84d5129604b4226849310be41d48be899c89af11bc4b544d592d65f244dc89f089a700541c3863927fe180c0a491ba89a300543df89a0898f1ceca50449f828604ec93988d30b361634bb8851c81df00541c3812d089a254c38e840901de02fc071935d24b503be4698163031e26640778958884b0a6c9f7935c825b23ec09643d79c96391a1e8d075152a42fc33e90b9213625cc0b189770ebe4902096c25b04ae038409643cb8e3643021dbd72b1c963cf21d3cf7705463c221d2c457276a1c849a3438f9f66366c7c882a91f610db624a90ad27590dae3178982864741540cb9576850f086c23287d884f7185c3ec41ad8ad65de200ec4611c29005600a801d252e25ea00ec01d050e0054013c3870f7d007600e801512121a64349868b0d3a086c23290670e4e009c4ee871b0fb2619c2438961209626ac0818e72804f0074345869920ce1c9c0d680bf08ca086c484827b089a619c3ec8469004e124c42f886320ea1fc49e6925b135e240caec95a884f70074232821b04f50bc61929856850f007400a890906da0a1c1c389e2850f04842b58e3f12f638fc12b8ef31b32096478486930d161a7412e894b134e0c8c3ec82f12a260bcc72b89c71efa09941b585a3103a0f8c2358825092a0a1c43186cd0da24d9a1b6c01d043611944d383230fb10bde47188e91092219c9d8429b87fa1134077d00b22de109499e401d869a005600e845d002a008c22f80ef0946127c4848f331cae56cca94401d93921a74345869905ee1a4c10e904b0536242400e84a51b7e35d200ec21d12a21a4c34582590d3a095ca3f801d0dfa26643b78f7285ef0a6c34c868b06761ca44e4821d21d2)))) (q (q (ReplayFast.packedGroup 6 0xdc961484584e24c7c049482dac0a3b723d9d63929611b3e22690788d271334b15460fab42538c49844b99096420423584b88b7b1b7c91f44b984fa569a05ac89b097217ac504889b097217dc05a8489282e24ea272c6e509c914964448864849b138c126450f84da52f205ac0b512d912e644d84b90cc222bc441882d13e512e644d856513e512de3be97e6816b02d444d862d0b7a02d410b84b70972226c3168645108a239c28785250ebe426a287c89b0c8a058c2874525816a116405a8217096e12e444d862d0c8a2114473936b016a226c3168645096e12e410b860f102208a405f85e72e661a4c455865f0ab62114473903d28c202d444d862d0c8a12dc25c82170c1e204411486931156197c42288e70a4a1b3c4ef87b308e62744a23890a8f6702d444d862d0c8a12dc25c82170c1e2044113884511ce179c3d9819503ba24d410684131217430c4e146cf816a226c31686450d9d139688a84e500f63e92287c0b5042e12e425b850e920b112c24648ff8896069c323945e911b120c3bb87ba91031efc09040b5816a226a295c47b0ca214ac438485788ca038411a40b5816a25323efc4472ee9152e271854b3072121ca1940e981ae03a401544b3846210bca0b40b5816a12cc2fb85f3125d14be38e9684802f122400b44b3816a1f7c3af88570c5612cc25b912104624ffc22280bf0f462394446852f0e42267a3efc8570c5617ac89094b527fe476c05f89e713461c843ef4857a24252d49ff885713be265c90d94a513ce23fc32181ac90af08c422281830c56179c25c84b711020864322846f0f66215c0ca885d22260832440d3ff017e08c421791210c562414a0b888112792416118842f27fe2414b5680d70bd625bc3298307049124162f589fc848b08c49ff8431085e036c0678244904b4e34071863f2d5a05cc41243e587ca178a47bc6510afe18f410d82473062494c12d47fda1fe152476946c3a6761972214c75f288d02d64a6842901690936327857f0912096ca75824d25f21792295c549049102d6504889b0a56226c05a896d0d8618ac25984b723f239fc48580bf0162096c07480e7120a1ff447b490ba45e193c2448d9f1cfe15fca1382568d8747e40e381c31cfe1344085887c816b226c05a86c30ad6242c865895a921718ac87b88fbadc6239a444c88f2ff51b0e244864f0d86279205ac64f1136244405a83e307e21024444877d090623ec967895b212a249247dc1c9037e245a444d0cb137502d605a8865111e19842b389f2816b1134245864f2eea124423480b50efa275205ac0b50f7e1eda3c2d58321fd1b0e22f84d28b875b2c9da45bf8b0e070c0bc8ece8b7b191447d452b8c8a247225ac44d2ee910a64a685bf085222240c194b5121a242c32186c3096612dc25a89df0ac219648a988ab132e222c23293e50a5512d632184b9096a61b42e188a91156225483a85bd0f0a61d2486d4b503061b0c05a890d140202d44f4863d127e1f7c390912113491f7e25984b70fbe5aa249fc0b5017e032411a84651349222621485bf224208c49ff8431085e036c06782450d8602fc05a84b3097212dc49f8a0112e2269410c86470e42215c444852e927f190c47d893e928b06c40dd84d0848b56d449c83070489250e49c979a927f02fc06d80cf01c2244c49ec4b3096e25543fe8968904b08cc2178939048a60c40da8825060d24e6087810b005510a62df889b0c8610a448ec219127110a6a5a889b0c8624744b1844d08512476b56891d27fd10a631584b9096e4a24214914e927312dc25c862b2511248e24282d30489247606b8913860e47e22dfc5bf127524461fe973087af2424240863d048a41f40e0861b09a20f5c43e4909821e505247dc4b9096e086494445c3889a23ea2dfc5c30b7d240e315987921ed23ee25c84b71b5610a494448f3887a02f22e1c1990b8625b2478c6530d5916fe44d84b50972190c2df8899115a61b2470c6ef1cfd226e05a8a0e90fb095c91748258c360f5a377c10f10f91ab622f847b09a5009e23d80271da5170e0ca91f8896309f41da40b58962279400486350d5a192cc1f87bd0ee219dc33a85e70c06170c3778219127a244c323863301691bbe3de86350c9619dc33a85e70b861ab4504894d0c661bba2e1c6ad141260fc3b8896d097212d4bb981950b86226c44189f30ab620b205ac4b9096a2092004c7bd211618e492186650c723b4c004821b229202d42c648978ade4692442c34120d520b625984b510591ab635684b113c914a628b80f08a1f19f43198ee2896312c429489f8896312c428789f30bde2824442844d2b92225c4ea885f2ee9225e436894c910b27cc2fc893a8a1f192c31b84b10bce19cc2ad89f30bf21bcc83390cb0a1e2474492871d214e4eb2287c4b113e617bc4408a088963192c22688850962225c28744b1910a225c258488593e61bcc3258489110a232673f92f921bd22ce2b791de910b12cc25a8f351e961aae8d191d8896317f42588a088a1f27cc3798637096612d4339855b0ade143c44288670d5650d4204893a8d5723c43558916912f27cc379860311271c0c7b14881a4364ffa43ec10b04ae4e3243cc64b10e718dcbca867290db41d454a867d1246426a04bc649012d21ae12c802b099a16a2258c93b096225b22f0d2f90bc11aae0eb86aa90d3) (q (ReplayFast.packedGroup 6 0x58cb8f80bf29d61dc49d5875f218a1c5483a885d1096121c4b98c5b2bee5694477962b2a66015416940b5895202d44b649c982c200aa4b6c44d12da11bc4e48c2292db1134249885f20ea4f346ab480b88de25b205ac37704fe12a426c8aaf043a0b044f186332cf202d42358409092a217c54a82d51a36007469b40b58c6659e410b821d05820b3422684932baa4314405885d10be27ec68d871710962a5400e95f72bba1024b8f867d1a6e0d3ca7580c10186059442a877118e602d41d849e3889a2ee44e4d3cd132f1024b7844d98c721362405c633089a124caea90c510be346c38a8a9508c209b4aac971e84ff09fc2548aaf101627244cb8c8917e61a24bac885d0c0e41bc4da823e932f265c557480b84fe202c1bb8aaf133a1224326821d1cfe47e4a8495830172509c4f7858d0b2251f446484c110e509fe40584a919ea2abc13f8997a2aa218c3f88d51184e265c04695f084ff09fc67a49978ad2354213fd067177a455442f8a950c665c7c05f846d218a1c54245899708c20d2c18182c321f502d605a827e917702d445d4281816a0a023e2c0b50f89003605a800c8f9702d43e547c1816a1f0242cc0b510b122e605a88b88d0302d434048b7816a22da3e4c0b50f9120a65dc88a516f9202e2548aaf09160ddc405872d069220a4317871b114a43142368c88905353a465c480b955e202c4f1864d1051278e4e4844d0926217442f906f20ea4f345dc8cf11846086c232810328a208e43038197275607ac69b875f1a3600741ab818f29ce0b941ce49c988de11b45f9480b8c662abc24588c12cae4554b3c846d10c6346c86284091062118438a925d017e31cc40594bc90532724226849310be41d49e68bb908ca20a24e4c46d08d62e2c66c89bb88ca012a254c9bb1a920ddc4e487bd155e4524c1f8739133a11e422e84a906760b044f18d810785278e3bf87592f71277e60e85f913bb1bcc3cd49d7acbe2ffa4eac6f31ad9274623c845d0582487c40349c993920ddc4e887bd155e309c4da889a93a318dc10e864d08f642ccbb995832a1202e4a8387bd0cea18dc8a4983f0ef618942c6858b24161624b15452d8e3614b21dbc3b72e5527265578bbd2cae355a4e3c6350ced2306b2b8cf08ac7595c61144238e36158c83c87490846107c46049c3a0b649e24ddc377001235224dcc1e11d9926d60818cf4935f1d7c3cf49ab8ce23ce24d2c633267d0dde4d2837711022aba4d2c9a51681269e2358cd8934b2abc2b5972f06ee35224d1d5a5217607424d0c2d129d5265e67a8d1f08da26fa1bbc377155e265c5a2865313421ab45e049a184d2597c691499f955e26764c28bbc932f0ddc5a086530d5a265a4ccc4c3011a1bcc2884997977a2abc2b597612cae22ac6ab8995952a41d44c8d2790cfa426ca30898f817e058c3af8715131b5a644c3c6052e652616a638cbc930717dc20188d092ff5474c0f497da1ee347a4bbd65f1a3525d6229978086ef35741bb8aaf0c5625d4322897708de1134c06497786ee35224bacc15124a2b6a4b6c46b181524962b5972e88532644ab84377955e10a45a282691a46114c492847908061d9c4b1965f08ba0b045e0821b12ee110c471834f10920ddc0b191a892c709a46918cc1277e31ea492caaf168a09a46918453124a3304b2f8bc120ce356ca6686f518f5249667c8aaf04d2348c15c94c727c22f04b648d5a88532abc214892512fa25d419d880720ce2d044be862b043619144b6856b12c6197c62d8d37115e1bd438d93d492eb25d4557497d8c8a25d422e833b0c5615ac32f88ab20ea438c87b8b99158a41ac4b68ba292df43dc5cc4925955e10a456d856b124a25fc5ac49258ad6531c5f2845d0676438cbf44429955e18ac492864512de10a410d845f12fa15ac4b8865f20ce22a44558cf120de41d438d978122ae460c2298cd90ebe3334835840d06ae562470a497daefa2aba214c96f0c8a18acbbe8b8b0ad6116432f88a9115641bc54a907522ae089c99f909b19b2058c2148ccc924b2b6c2b5892516b225f48338c230e362f4cbb0975726d925fe56d862b2ec222ac83a90cb21ee2ffa4bec56b2fda2f92492cbf30ad62b6ca638be508ba2f4c045892518160fcc13e97610dea22bc41882b2924b597cbb0892517fd25ee1ab936292f32e8c99f8d0292ef1d9c22993cd275a1e846ad8cc10e2a03b44a749758c8a06b465e4973a1ee31424b1c6450c5615ac32f88ab20ea22a483781ad08be10344b182c1077603ecc12823f0e2a1c6c20f94db0f461d9c68d49718c8a5df40d68c8892df5df4588496d832e25ae2b584be902756ac2b5881292d317dcbaf4963992e2586315933b30dd257687b8ccc92b70d5ca3a41eb8ece07aa4acd3dd052a01f47684955890a615c12481af05a5254685f90ad27e9109638e93ad0ece1092025c639260e125c025895092a7118c98386392926062c4a8952b2aaa480a4a8c4810b6202c446c494d93ae4f4405883069297117470a840d05a209b4aa6493f90be455249ec4090a5d24ee20e83dc926b10246d5493188da4542497d0dd115524961ab840d2e452476455871b22fd245e031810511132a5483a88889223217445488dd092261b43c8987491db18cc476490d8c961ef4a56490b8ebe492a44dc11f1cf1222605a84590c6619f411493cd02ae) (ReplayFast.packedGroup 6 0x192c8a487bd0e6211649a98cf11846040c78f8e79296e2302212c0b70082109405a4205977a010405b82050169254e3de94ae921b02d4461c6371219109623d864d229259acc1f40b7808202d421280b69017180c307c4cd0b591096557860f1a921094a638cbd05824334461846f10162ffc207835708c24d8c42f95c117a5230e8668633089a4314249871510be218c54a883124f202fc68f84611aa20c144968c7704be101cb61442591862ef483393f3089a254c2378bff17ca0ff42124953997a5acc68f48c391862d641258bb891874fcc22688c308de308ca6686f517a5230e3768d1b20164484191460fa6963524307846b1a71183e1e888c30c66113410e848709264eac862885f0ebe1c5454a907524f202fc31989850c1e25f2461c3d111865ab45de48c3a696254c5dc8d3727e6136423588c31a35254e9a58bbd1a721c6c9f9846b2016347a496cd510dee31da460c6032f391f5e2179582816f230402080b51a922abc05b811f0fae421a05bc64b177a18cc226934b091239fc3f68493218a217c38a90752b06542405b8aaf177a18cc4be90a3133923be1f8918a91875acc9c28cb8918302d4020864b155e23041a4823127fe10bcac1811f0fae3992460d12101690106460848b008123066ae88c100822abc315844d0ad65dec61348c1aabe1efcb3e48a1b0fa346a3f6c46d134d1d6e2328f848e9b5ab41e846e7a38e228209ac56306c1010609a8d49016a2abc020896304d2348c22e833b296a2f0487190c31186239c82f9279017e253c38a8d550ad21d32020c041133e2abc2b580410eb602d43f69299124618ac32f86e711551fb602087ec8eb702d455788c10ad61fb2020c0b5155e117419d88ef00821c042b5862b0eb6438c455865f12471914613475b8c562d647dd896e8e030cec380404186760b0422e8479016a2abc10e91f1265e420c2b584431e220f44ae68577002603aca9b8361129e1d6c02048ef86762abc833856b213121663e48858918318fc87f96ad1da6035c0b9830712451fb62bb88c08f8f1bd46b644a98c56197c1bad101276909fe54a906c826b09fc05a8d49026a2abc254826919f2048469187670f8e0dd466047c7a98e0ae4b638bc086eb2abc1348d230ece114c6158cf9020611d48338bc12186568c46e88e311ce058c83788490fa2417c11c9279032a02fc1ba8411041a31ec2f383ab8dea10043ce437588ba33e469e83ab06a20fac15b837504be0bf425287c718f512a655784a912e2309a254c1d7155e117483384a9184e1fb4208856b0c561914bbe865f115641d44bd895c8fdb15ac31586452efa197c4d98cd9115611cc25f8a9520ea5ddc0d1819d218622ea3ebc9b5184d04d66ae847b016a194c73f95092b06004405b90ff133e117409a82fd0606420c9b84135843a11ec73f86532a1202dcac180b921fe267c22e844323f206bc07d957f0e6604d420984a52da247f209acaaf0ad61f5c09a80830fda1fbe4ff895323551fb6557856b28521a2c38a9698826b04d43f687ef0fe241d441788af2136198469c8c7719ea1e443c6959a8faf2e2c5d1892d16d9143e16f82eb0885105e20b80c9018e2df220bccb9018a2ee2143c6450fae56aa13fc0b5155e09fc14394b50a1e356cb2b8bc0850f11ec05a8aaf082e55fc32987330aee3c447b08efd094a128c79288c1050e23bc14f82a71dca3d5c4a9c6b713d523be639965716d9230639683231eb10a1e8fc81af08f6194c6cf8e7f2afe0874143894d233a560c221977f108620a6b6885638d1e1a54a1d450f89522304bbe856289532e2cbbe8b58882f15acaed43238e361c7465c428782fe039cbbf427f99c6351c9f09657195644845d6425d88de0c8a05ac0b51681092e23786ec816b02d413f84a9155e092c65e949d10be2a5412e94c91779097665e949d10be41d441c848704ba0a1c9d68d1e850f086c23194e706ae110c05f82b71141097665e871d04b9092e1bb8287016a09fc2548aaf133a2abc65e864d0c6e092c8fc8195082e070407488d302c6102424a88610bb207bc0f685e7011a21ca20bd1f90496432c242848b219e0744204841702b227bc83f909085e3130c2884287816a12a41bb896d155e0a1c4a98829298e595c65c4287889a265c9e68cb9275a346a05ac377095209fc05a828720ce0bc44b9850f08de309a287c73705821134249885f20ea2ef484d86330ebe23bc00e850f0c420b44aa2836692e7192c16092d1098e143c2378b5917a6275c37a801d0e063632287c725089a122c249885f152a2ef4319971f11de02fc230850e85e310240e784870582122c1788d3904ba1c544b98f0b1b0253bc20b49738642106c77b8f331d7e1ea41d6800085e3073c245841b0c96137c3b8880b089a102424888610fa23afc69c819713bd097640590c50c0e309c12e8d38850f0a1c2358d390582087400e906709161a6424a885f20ea2ef4319897c850f419c10e82c1050e0bc4204844d0926217c833848b177a438c2309006850f419c10e82c1050e0bc600e82f111df1134249885f0dcf41d44be4287a0ce0a1c178c63317790a1e245841b05e2431438a94d70812419c10e84870c6e0b04a7587712a322ef44df897313c61184aa0951d2b4a23bc373826b050d278e22686f526f617e468a4973889a124c42f8a950cfa))) (q (ReplayFast.packedGroup 6 0x25744b1407993a2391c771833b2332432c206847900f211747c68d731b023f7a6b9c2c10caa15dc6b98d891f160bf44aec95d30c53e367238ee308f2274419d9199081a0b0403c845d0caa08747c895cd2bee53bc2bb8d7306fa3e349088fc500021e047ab49d19f32391c771833b0c9e36044e84f999c8e3e647714fdf88f20cec8cc840d058253bc7c687252bba574a7ecc7310e893f1623c833b08ba3e44b50427fa0ea09fa7ddd3e314f13ee69f18a48877f0efcb924fb5a012411a771cee300f217fc32a8eab0af22a9c2f98f549f673dd42528f109dff1164bc04ee39dfe01e4723864f08fa1ee419b870d1b32374c7714f3188ee5ef2151c2a31dc93bfe77f92c71c8e193c4cf95e70efa1b8cac094209dff3ecc77f8fb31c8e12947984fb380f22992798c703015246aa77fc70301525c9213fd36b04fd25eeb68897a9b83370439d4ed7aa7a03b4798497192e23b5a03cc56b0caa15e403c4d038f6e340c3dc407980f23d82739cdf71c750a8e7da82a31fb13706162956092e711dc81f4337a8ee0cda050c2c10f520d842f28621088501e672380a112e637041af94b306760b0422e8e732fe601e48cf8f1d1d6a574a739c0a11c8e25cc6e0835f065a1c04a59847906760b0422e864f0f52046c7bf80d9130a17943108eff08220f722f2c9e50bc90d7e378914b08f20cec22e8fb308220a3c9ed835f06ba39ccc054fb3867611e48a586f10dc60b047d987230b0a544491a81bd1f4d3ece19d914b0de21c0423c82c108ba253c17f80eb01b22614a88923504ee006c7d3862119e13e9e32787a90bc90cd619d86f1051e0cd24b9ce4701420cec6c08e47014225cc32789d092e7370472380a10676360422e833b08f2201c7c882c11f3253bc7c5951d0e4a25cc17e4f998832201a7c8c2c1043a275c075951f0831370672380a10ad619542bb8dc09f1b11e43d487792a6d370619d8f1093a3201c19d82c108ba0f0c4e883bb0782508497c97f2877f0efc8bc4d5ba2024f8a462d5090172374a43bc77d2b711e2655a965715d51b2696395f3037e1b222e9d20b1ab5165e32795e6893b3bf4a258f24874711eca59941d0832129a050c6550af202842b58f108143391c32a84a5093a1c0c2bc856b1e4a3d5c3c4811f1ae21944a598d9f0492507405093dd1bba3bf43c98f550746174c2ea85930b2e3d1c00089fd10ee3a7a3c4c6551c8e15e4381856b1eae12943c488c51eae3c947ba82ad257e3b923c4c4a51e4a370417a8f590e7a3d6c3d487890001028e2bf943d1f0a028a7c3c2c30179356e6ad873a9f0b01c403a93649f0749e455c4b7fa1ee2dfa780c3031e3a1c9a451c64f1146443cb694e0b9c163f1a2cacfb91fda0a8c7cc429f8b2a0a7c153960a853f3ba414f8f008b9737a489f8e56874711ec328821d04920e8c05c85ca9eff0cec160845d26e6253a7bacf571e4a0a9c77e41d383a6370c6eb81e91bbd3dae308861b0aad3d7e341927c9ea33c946ee82a51df91c2e23c82c108ba253c78e870b0e4d208e10f88229e874c4c1804f3d82062b62798c2fd23363c7618186bd05f926de03889b69e0f40fc3914effab22110a3d3d0f10f4d387628685011c393bee0e183609d1f3a3c7bb4ef18ca206e434f4c9188c23242723c6551c8e3aac7214ee38caa15dc6b98f609d6b1ea475a49f18eda27c276ac57f0bb601fc8f64ecf88d611b466b4ecb84b647e275ad2d109c53a9e3be83dc9d2f17cc60d4e8f89d63d4a73bd19f1ce703ac4f445df8bbe176c0de926a9cd7213c73f4e55899a03ac2a9484f8372194442791dc9c8f15ac32a8e438af25f5a720c41d1e6538fe2f98a9c9bcf3d1c7ab84eb09f23cdc0248ddc9b7f191432e4d979b2e366e6cd84eb2581366e7a585051bb5365e79a8f3b09f237626cac21f29a935fe0248053041527a64f480d9005535ce2af8aaa9adf11344884d618c8a294a6adc2c50605026616080988bc70fc42f14d438f7e3db269ed6df144134de20496dc9a071dd467883612b0a138a678c6830d0e1a141b0916499c71914b754cd98e1a02e428e4ccda8ee1ee2644c7891ead31de32a8f1898e722fc5044c5b8f7e540a624c3f718a9302e2fb8a14975b0d8434791fe941f283c9fc4ba38c264ada507d38b23b5283621e94be94130d5c1f047238e4a1c8c07849e993d200aa503c5a10aa12806c25866093ff09ac1ce49fda806231cbe3901e93f7467405e469f890a1a7a2d3d2a52572169a3f9c6610fe604da4fccff51c3213b47fb49f3a8564b424f8c4cb2ecd27a68ce8fa093cf185405e49e5a23e4be487745878042161c98d49e3916a219cb3b4985837a26122eec1bd0bba01d410549df8872367c8ce49d78ca2121483e824903860b4a4dac5611a8926ce1fa9360934f09f41d7499fa7124f9cae9499d8e621dc4ae94985836600aa4bec0bf2c2125ee8ce844292e70d9cb18497183b23ad24b6c7031ff1230e3e4882a85930ce4164872a884b1cbc74d4061835e05cc0304205ad1604da05bc451045102d63ad83d0808302dc02080b51186081220bc68724ed0c8e31b86690c4908161028223155e109407a872d0446105c1918e4e884b02dc21297d50081258e19d82c108ba253c17e86bd23364a942d6495d8032467a486d30f2c85109621280b7121a0102212c205016e010405a8aaf084a) (q (ReplayFast.packedGroup 6 0x1c9a0f4c1e90b0b157cb9743bb88ca0b040708f1c83d30eec34e81e919f616144554cfb8c5217dc2af83530cb1161683a93b50b0926a60868111005507a631486452fc607a445590750c523fda0f4c3bb22ca1a74322862903d1063623282c101c20cf40c689a926e21f520f4c8a9115607a4837907529ce455c0708fc483d322a4455906f20ea455c87b8cfa83c7112c0f48e7d286a20240f1983a83d3415c2258e7d03d250d234ec3bb22d6459434e911d115622d454a88672e06454424a469d8c8a449432288a9115622d48378a9510ce455c344869ca2d70eec32a916b01b145fe20d8bc91e6545c632a916b8f7e0cf478f5165877631da8b0cb572e7e2f8a8a8c4092e05451e20e8f3315c72b8c1ff91cc87770eec06c817ba1960cfc23c97d3043615fc31e976902f61a5c06793cb02223aec199435f867e0b04895835ea27f0cfc83582c106bd05ee22f976902f61342895c0e120d1449631497e29ae717dc2af8d72a24711643229780a163103483643bb81b20eec19f911d115222ac8379075276a4f8cbd68b4916e619148ab906b16e90eee19f85f7100e0b0422e84790caa447445488ab20de41d487193e3077641a4ad28251022242c40a9c57102a50eee3148b4d0c8a455c9e68b8f083e3604bee83baa23b17dc88dc55f0cc1444e2af9152a21f094478e442386820e8a141d4b901960a0a1afc45f01c226a4b6a977e81b3108c06c807906be321453f8b0d220f15acbf6435f8c560d7a47dc56b11f645f2649d33f1925172eb0b85ca9bf7410c5558cb7176e37ecbb0435f86be108c06c9107184219443568079155632dca638bb6a20f03642118f65a0860a1c55540d9884633bc315842316760d7c2118f651842036445597a12ec10366438847b0ca209240e1893920ea45f49f18cb71a320d0413580d928ba2eda7b2cb3b08ea17dcc37975f05ba22ac69a819520ea1df47b250a399924cfc5c34f65afce4f8c68c44238abe108a4bec0bf2ed1108e211897d18170324306c6290c1925f621190a312fa0d7a211c423214601e4579871b2ec222bc3e9936d1859108e1af90a318164f8460580790e5a18a4143910708465d3432886ac8847443c23d8651255e03ec124871b08463d943989180a21f18a41438be2a20f441cb2b85f7156d441e33088ab115e2a543e98293220b1c6c9b68b5c981701e43968e931b1e222c4bed73f276a12a447386410c8a223c3308c0b0d5a5d84509488b80f218a450c97611156222c83a97ad27c628c4535857f0c7a539c4be8696a2030324b8350fbaf5a2d5a878d0b92799437e20c97d2a1a317cc2fb8ad4a19343dc5fe50b988b242e2851d0c92145421e843851ca1931c0c1af90d10f524324252800121be32266448f24a1df5eb45b550e98dc6560286fc6550ae14346381835f0caa43241a0872d0ae23d6c7ab873d1eb1432632a85711e2142e62298b4ca15f5eb455b50ad8c525eb45bf50a38caa15c47b050918bee17cc58550878e22110a842d5eb1ed912b6256814310e141fe0ed90c8a0fb26d45504ed788ca3b5a25cc3ed097123fe23988fe8a5b18bc29640658ad2019273ec62d2cfd01ae0358e7ca0f315ac7554a0d88c22832405c18710151a662458698872b10f41ca46a388ee1a8a2d8c4810b6141c603c8040a0db0cec8cc5069900e0b0423c833b1b021174a8f506588924d7282dc46f28bd39f636a8e7ca0ab0fdcc3950518c5a196a825c46d08de2fba823d80115650d7ebd0835ea04311bc80fc62b089a36aa803c44d0c5624d62fb8934920b0fbc4824ff98abe35127fbc71b2d5127463168629170d179607094e686bf27441af89d12e5e27442f286290c8a197c45a88672b822bb27fac71b025517964e885e52e5e2b627efc2c3058a14727e2d3b519353e4659691571a4d1fee3fd800c973b09b483449d19a8a193c2f28b9d2bce18a41a9865f115e1f4c39889d10e952e766a285e5165e34a41a986290cbe22a4837915718250d4e3228c12810f44f4043428186a60a02306c4a9276a1c84306931894232cb42548af88d3b5d045ce45e58bca0d7c34e45e58bca1a747c88fc5161e321c45293b5150223a406c8867283a3b3c5084fc58bca1a742368fc508da2bfc390812a998722d443391548bcb1a742f28f909423284482a8cc284ff118413f4f919f222e24587941d1d9e335c1f783ca9f235cbc7c84fc5889a3e662fb84092ea93e462368ac3283a2c9c1f883ca9f1b5eb455c4ee388da532a765caf329722ae24a1c4492ee91a76765869d0cc222ac83a93e31286342a2f2c21d0caa1792765cd4517561a746b9c66108b240825c8d3e31721340e06e80d11d95274637a8c6292c71c7c3a4495d83de0fdc2058c549287036472345e58bca391a486c25b049123de224918a8f9f19442bf85bf284e043c09e887c8bcb47e40e1865109120364a0e84650f7e340a2e1c44d0b8516fe31e865111ee036cc1840d98ca216fc06c80db019e24e412d824681b319442df818b1286096c49c80d88b0b5b6c5ee418b88c6062c116435fae5e2cea06cd07d0872279cc1840a1ac321bf203cce471dc64cbc7238ee300f25f7c7238ee300f21c04a59847906760b0422e864f121a0d7c08d87cf1efe0364b1889850f5202842c285e4921b391ca59845d1dc6201c380847906760b0448685ff296a) (ReplayFast.packedGroup 6 0x36483f85d32db63bfa83fc0d90ba618a42f686430cba22ac83a97ad123b5a045cb45d3955e5b6c68f965f1779080e32a82030ba6179685d8d9921621efa2e9c203090618a406c85d3123a41fc32185ed0cba179453e8c0b149a194c7e38a5ea0ff1794557491d8ba6080c06c891d1a913f1e2af8fb8923b18a42f686430cba22ac83a835708c2120c32a891d043a56147ddd4a10f7e5412701d075152a380a48ec6292f5a2472686c19102fa0dac49c8fa498a31184a2a82c309060d5c10e958504da09ac168836b29d631cc7d2491d9706302c5a848859f7231922e9c2030ba622144a5875f0c5217b4321891d0cb9252e241846106ae086c22182c32b0a1034b04894b2e225f9c03e9000910b080c2e9888508c2103431485ed0c861974455907506ae2e4462894551a1a0b7c1cb875f26a93ee6205909c9a1b10342f680d9251634342af8fc7145d343631485ed0c86197413f88aa98a34d8c5164b918c8618a44b7d851083e5e022e9c20301b2221455742038c52036410185d312de2e44321818d12ea2a225c8c0d9031a2aba4b7d13f066a2abc07d86430bda197445488ab20de41d411d88f11f71174e06c85d30e17352431485ed0c86197445590751721174e10180d90ba61c2cbe7911c8e1718a42f686430cba22ac22e833b20fe18a42f686430cba22ac83a88a920de0b0422e833b090643c411d80fb065e1c2c14782511b020d7404c45d3955e174c32080251245174e89288ab20ea25ba101c0d90ba6080c6288d0d2db6100c5444d0d89060f8c6868eff8c52190c2f6865d115641d44788fba9a1b0d04be94c51a266100c68642038ba6314457183e309061174101911c98a303646288efe8ba703642e990ad228a5b6c4818a88a28b5b6c55750ada15a18a447880d9226617b4321865d115641d47ddcfb918163eea899caaf215b0384bb445d381b242b462885d3223b18a432185ed0cba22ac83a89032f5a28d22e9d0ad0bda18a4321865d115641d445685d90ba62e46bd68b908ba7194c241845d068247e448484a7032a07041e283c903e20944a7580830ba6468cb9293e3189d31465578d490ca60874241845d068239fc8fc8909094e042c0e083bd078a0f241b582512b0a53ac39d868323463d0c0239725285225d462850ad9dfe42b4887c6290c8617b432e88ab20ea43c2856c6290c8617b432e8c0b115641d48564eff9dfe248c8924eff91562a543148bbd267e347a4b7c6291dfe25ba84ec8ad0fa222bc3e986f521a64274b70469d858e1a721b9c44704c258dc2158372a15f29bca5c8a38934f0fcc4d34dfb833637ea148c2912fe541fe83a90e327c628d27e4c19b0ee617027e3c40b1f8e5c047e44fc5aa6a268a7d3cb59267e2ffa7c8c1132a76613a6d5d3b5195131de9da93e3192d302e23a985081b305ec06c8b3a9557159433041c78c565d6206cc1c701b2280e821972e897715fc34b40d981b212ec0bd81c71556189c61089b58c8a401a313c46b08de301a0e3c1c70c4e05ec1948a9f0bee26d433094d9194d189e06c84bb065205ec608832902f6071c73e8ca6838f0ca40bd80d90b6641c40e384bb1821071e0e385b320e20384232832902f617dc3228aab1a4e065c239975f07ee189cb068a0295570ca463b41c782f62edc0bd81c700f236ac7c881e31842507431684091556501c64f856b181536ae194817b1a89078e225862d0c8a11bc0f1865d1b5641fc16e4f918892112c5bc41c79f2203640bd8329038e35142048cb731122eda7cbc46b200d071e242811327ee071c94282c1067a54427c8c32902f6195431587bf22b23e4461086452fc53e46194817b116a219c7cb88b510ce22a4837832902f6191437f8f909f2f30445aa9801180d3dee2b59410865305ec1948b3a9bf7022c1f981f086530ca432886ad01b205ec19484bb00f218ac6fd4329865201e40bd8f7b17c2441c5284f7b82f60ca455580790c8a06b465b432981b205ec194835f184232dc73ed4d930dd0ca606c833f0bee05ec610862b2ebe34d42fb817b0c563084322865d115641d406c8bb721863464945840d08b6165c1948d811c29324e5aa933f17f5250e6498b788de3250c50f41e98e3e07a20bdc6f102f6410a650c46b0dd91bc6378817b82f6194401280d8981711ac7cc4283889a5e020f4c4492dae109c141417b82f607a456c4a11a21e0d9a445c2611f2d05ee0bd855f0de301e432a872d0cf71c6cbc8417b83d205ec6e5867b0c52191432f88ab20ea3fdc508467b81b207a48b8817b9b96191433d80d90c52197c455907502f6222a33dc6290c8a03646e5865f115e1f4c1af833f1942302c33d906d090e5694160833f20d20374128935702221cc439c86f1228a48d47d3862129de1c548998744981718a4322865f115611746054ca18c52372c32f88ab08ba03648588c0ba1c625d455d488b895242ba3cfc561095107a64458561181607a403c879f11161584bb088af0fa61c6c9b68bc291171e7c0f480790abe5d8445590752e251e7e322888b0ac212a40f480791116191431485610cbe22bc3e988ab20ea1e7c32286290ac2197c454906f22ae32823cfc5610c521df42cb87310e5a1c6c3a28f7b0f021e7a445c1e9208607a432284a900f21cb47498d8f111533ee7498f588d3b11fc8cb43bb88ca038419e87d50776)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa8a5f7c18d0ca61ab4151418d8546432c0c643958436118c1ca8e1496f318ac5c8418d8c56036400c82a31aae2de45c888ab116a41d4433917d19262fec6088be122aa36240c68bee99272e44454906f00325cf46a24b79934618ac5c888ab20ea22a4837893530a2302c11d841f01f61e944819815066a33224d1cc2312c2346a49ac90317f50a8e00c80d90c560a8c4d18b91115222ac45a906f20ea219c49a8ba92e7a2d5410e8c5b22fa45545bc90bb170d24d631580d900320a8c4d18b910c8624d464988ab20ea36ac36d917d194d36ae1ab8c5108c2380a649c62b01b2006415189a3172222ac54a933f116a219c68494c5189924d631580d900320a8c4d18b9111562a5499f9075115241bc649845928c21c745c888a920de19543df8d99126a42ec6a2973d17c124d65c888a920de190c6d58c11209624d26d5d73d1816337a649cd092e7a324a4d1c62b0caa351c5dc81e31846597c68d821d1a8e10242978cb9217600741628fba8db717dc4d142a38c56120c00c80d91aae2e4445590750db608744a1845b06ae51546d5917d16f2196c1519585058606443b6836b05a25f9a6d5c45b1a330d5c2069362928718ac06c80191aae2e444558a9518b64cfc68c46db8c56036400c8d57172222ac83a86db12862d548be8c0b16f242c45c3494386ae103422d972317211b6e31580d90032355c5c888ab20ea2a5464998511816107c8518dab045202fc8be87a50db6250a6d5c01918b536262f695ff07f65cc45284d7388e61dcc89a4c77952e031464f4c5b92062e5243ec05b28d90f5e4bf843d2aa509ee22f933081430d44050425792120f5c085827b10fa095c21880db09a20dac9c04b918c8661225a7c4490abe5dea1bac3750cb928be32189a788da401a4d1c65d116a219ca4e481f88d6207cbba45858aee362200cc5850031174e321828284071184a2a40198406174c00c46e3a8ee1cec37195b892f3194c244957a92df2474a8442038406006432a8561024a316a48ec2c3003a541a43fc9a323f10a8e22e887e84070a8c32986ad0032080c151487f98a21f6e20692868cb71174628840d10fd080e314812520e217b42b086430cb6194c2448203024a41c432186290bda158432d87db11550a8e15180188e17036402042a38546174e39681250ac2195433d43f381164a7a151c2a32196049483886290bda1584321865b115641d4b409781083e61445fe42a3824a41c431485ed0ac2190c32d88ab20ea190c314978107e643ea00cc01901b20a8c48e43f3883e6142151c2a30032174c86583f30bda190c06c870b0c52197445590750abe454cbd68a308e17194c10e845b08fa5f3c73f91f91b3e042c38597272a8653d44aed2e51dfd1c2e73f810b0e5a47e4be78653043a116c1ab840d28aa41ac1b5963d29ea050cb1987110b3e0eda1f9c0d921960fca2e9c2a300321c2c86586290bda190c32e88ab20ea2e446b985d28e170a8c00c80d92196248ca5888ab152a41d438593b522462df2385cb5929722f92151c01901b20a8c385891d9a9218a432185ed0cba22ac83a8daa910b1c7c145470b91e21c2c31486430bda1974455907517224322385c0d9124652c4455907518ed0a8e00c862901b20fcc32185ed0cba22ac54a907505464cfcc0a94608ba74ed45a443f3997a5cfc5de42a3915641d448e42039f722daa050c471134d006610185d3003218a406c80a100822a4c2f6975f149a0874244865323f2367ca8389a32a11028615186530912118431480d90bee028419e873308361c2c321865d115222b44b7884b0bb21f440cd83f3187a11c482a897912b90fce1f981f101061fba050c2a30912087406c80a10582044c7e28fa4814303642fb82a30ca612242308733110a18a4321865d115a1f442ec88a91096106c4b7819b014230f423891f720aa25e699681630ebe52ea050c3f303e207bc0418163014125be7e38c54910b194c244870b8abe2214bb043bfa27253aa151c62901b2073c6a485ed08360a8c6018c550332102c75f42a3aebe066c5e583f308363afa00cd0cb08fa118431480d90caa1c2c55786430bda1974455907512de08741df82c1067641b4ae695f71f1653bc17e85772086549c8ea8019145e47fc15143bf81b21c2c4b78629155e17b4321865d115a1f442ec88ab20ea22a44258b4f03360efc8fe8a2f0ee20fcc1da897903e10efe399865308fa0efc2528a2f23f216743f743bf8e660efa77fd60329d50efe1df8a2e814337e48d180a0877f194c23e8eff1b3e0efa517d7ad145d3bfe23091a32422469c37e4b4faf5a28da4bcc2a92dc125be3148aaf0bda190c32e88ab20ea2e44bd68a2c8e1711f4230862901b20d0438586430bda197445588ad20ea17644b7821d0ca65f3c39991f9094e367c0ca83e31dde07c4ac2808312f25c9487749798ca6468c909943a92df1c2c1a080d9039e25bc0cd8ebc92df18a42f686430cba22ac83a896f30a2107c9d3496faf5a2d3a385c0d90bee446c45590752f5a2ef22e9c2030c5203642e9870b08ca25bc2f696db15265d7c52684890ca6134a4b7d1450e15174e10185d312f225bc1af88f10c52190c2f6865d115641d45c89681149125be4bc911d2f9e18a4321896f221d25e606c8aaf2f9e248c1af8629296222a4455906f152a25e48ab8fa68ba7) (ReplayFast.packedGroup 6 0x11bc5f38bd51a4e602438e945a8ddf34ac3df96be8b7f1bbc2df45298aa640f426585289c3f13ec70f4e6188623982716c013001e075270ec1431cfd385e9729452804b194c01283449c0338b4152c2a5054e0ac470042a59f820a9471c4df59bea385c15582ad1c71385e70b82af201d37d67ce8faf056237d22e2c5c5068232ec3968e911c3a4c247754e1d8b8a0d0465d872d1c393a4663c8d2104c232fa70ed7971edd13ee27d8e1d0da913ee27d85070a123882717c077228236ba2e2c5c503ae1efc8a34e2da01e385c1548fbc9b873a8474881e11b853896717903109ea389270fce1f1c59349e6938be69ed30044a324f3da7ba53ec0a74eff81ba53c2774c13b1cfd3aceb93872e9d63003c0c94e8d9fbe189273cc34123e10efe39d83be871f0c1c30986110492091c21b810f12720e3c0b04e3dac520822199c3332251386e086941e9c070d740bb93809b13037c67f4d5d98a60d4462e46fd8dea403a359c40d06ae1acc37e92050db256e23c0ceb31d5a1e047584d5788163cb2650ceed22da3ba2263c4c705a23282693c26117a927762f789dc911b4bdc4464cff8aa615542668519005532869408366993f191c6ae4c9d820a33da649c3fd29bd0d6e21e835b2325316e0ba82088b8b17146ac4bef95922aea5cfc33d05824dd259fc40f14312cee2ff820a95930cf41608ac8966725141044aeb867a0b043ea82fd2cd205322e2cd4b00961c6c2e24ac9a83212147c84abb8f7e276a2e2cabb2f9e17146144abb8f7e276c2e28bf517aa1134317846d080e431a1f6c3ed218d289604e802a94330d5c93049db8ca61224b3649bb8bde3d8a4d1d39716dd26062419001259e43a43dd418587fa462a0bac175030a00aa4bbcc9d231116e61f888fe84ab1e742dc879684a7094c12a885492cb116c4aec4190155250e79e8b0e921b2acc0d38abc9173114c22c8aba914b09ac015481f8aba1bcc3a247dda7de41923e5c7b90f6e4bdc36f94770efe1724a1547898ca224323c3c45921ad05e6231949302f213441194765a29658c408d8f7e8e4f0b443dd470786ae0e72378c00121263da43c38f728db70cf46c046d5a04e40ec2818e2e8b975c6c34d8e1a86671b8488f833289572c9c1f88b2e8097012c5a143b58ece10047e6404b80960ed439684ab0f7a530c57e44ab80960ed439687bd29fd0ed63de83b52682172c56b845d08f64cbc58684ab2ee642cc5759149307e22fc1e48f0904fa2c922e5c7bd001208dc5129149265e2c340818e8d1cf23e24a5b85ca876b002438d87bd1efa36649a0845d229211f49a8870709560bbc171872730423bcc35883a70f12285a0fbc1cf03ed012e597804b167e0ed4474886722aa2c4c4408a2b0d125f3c56e404b80962cea365c1571175012e597804b04961b2c22693cd11d2219c8aa95c115c11b2e2269329279a23a443395c115911a660ca877d012d012e0258b3a8a5f119426942d58436119404c404b889a4f3447388e920be219c8aa824b0d96012c34c8acd14360b544dd8ab8809711349e688e720be18bc36a8a15143252e42978a1307fa012c2318a1c8dab11349e688e910ce239c82f82d5114a2adc565849500960ff42318af48d33092c22693cd11d2219c34c95c1142d1a66160844d279a23a443388e720be0b5424a8699003a1184a2a821b15651b2e22693cd11d2219c8aa86cb0db61bc436a8ca1160d1bc66508af68db7229437846d5889a4f34473905f0e3618bc26c90c508d6287c16a8abc8d97328456845c58c5e11bc86243b5af9a2cca0f7d17d1909063615190cb0caa036401883770032063469a862b172222b42ec85ed03de28f46fd8b6883df00640c680310caa03641bb8d3507ee17b43158b91115a17640cd81f1115641d484d94610d4a2a5433e816524f200dc3e888a9109607bc6fd80c1010a26043e587170ee61d84b7086810d9a0ed20f7ca630ee638f2036c95d059500c601890cb054500c6092801901b21b2c6ab86d507ee066c3158b91116a219c45687d10bb222ac83a88a9112a212c2f6864303de07c40189055103e1dcc5d489db0b8a5b841da94610ec21d9403646d58032063431586cb01b2355c32186db1a4d1b2e092818d003203646ab86d523f2065469a83f7003206342f68d350c562e4445687d10bb222a444a884b0c8607c40f780310ee61b2a36ac62b01b200640c68d57172222b43e885d9115641d454a88a9112a212c2f68643024a268c4a1975f12ca2d5422c867d0f4651843b983f702d21d843b283b50b8a5b840f8806d8daa01b427c82a9012a1f7438b88b8928718ac5c888ab20ea2a546038b9f28c2302c93c871519aa02fc4a78e7d193d0a8e00c82a312860364020818d0c86324c4818f9719fd250e4a188f112ed237e6b986092ebd0a8e0c680d912ee0a8c8fc950711bd23463b988d091bf39fc3298489031a036431e90cf19b23bfc28e42a3831a006406c862b024a0a8c32185ed172222a445588ad1096225454a85d90fa2316c99f8cff033647dc3b983f703e205a4365c3b50b8a5b8427c82a90d96237a4d1c19b0332301a4bbc18d01b2073c00c8655134617b449a81990c0a3b12151c9771771063615190cb0319062e8fc89091cfe0704268818b1271280e31596a8831b2fbc00c80d9031a01045018c93920634220c6c18d04ae)) (q (ReplayFast.packedGroup 6 0x41fc22d801706ae1a8c83593a91c3a485c774903c802f39fc08584890ca6367c8fc972700da005cadb95aca0ff16f432a87bf1f3916f673f810b0912194c6cf91f9043a03640e1878901be16f4831c45b0c76374c2bf8191099a4ea42d7838106fa015c01184a68b7b25bc06c86550f7e16f27e2c6551f8a03622dec6530912087407c91fd066e16f212dc25b1f4a3a0c49c44b18ee60fd425888530f3516362c5858d288d418647d8ab6923b23ec5ba4329923a194c244821d1cfe47e44bc95090d4602e4a838dd30651412e8d1922ca077116c3298489043a39fc7fa91f91b3e25e4b4686a303a1409e2b29778923b194c244821d0caa47e4a84891d2a19401e244821d01f247f4a3b86df058a25fa48ec07912393b4655081ad1951316e23d908308263b44085810f027e316a800c5eb2e093fd611983288a5745f451842338c7e3b4c29582329fbf41d454a845924f219f43d280bf02c61c54c1545f595fe17d46584343a88e433a095c12b1996122c32a8abb02560d0c7ccc2a316350d0e1a1812b1f3223845cb4ea18c8617ac7504f998256112c2368b1b1f323f1e2b28d129d975b6c57a424d899a132c1264ae18e761b842ed412b868604ac5708ecb071e2e22765cae11f8e06348658ab895c33f1c3168ae12b9e4fb476588b510ce6004ae08c3a9d975d4467a4ae1844603640c686cf16222c34a4f88ab115a22d454a87d110ce3b2c82b980108c2058c583835718a24a1c1ce83e30ebe46145704fc79f8e122c7e6c65515753f1ebd28b891f8e112c24586550f7e3ef607c91fd0dbe194c316821d0c761b3c97b9477241636ac386942b11562a5411480bf0a52155c70e85891fd536aea4f8cf48d9f1b3c58885e916151b3e2f685f519d504ae1a1848b0caa2aec09543d78abe2eda095c12b01b20f5c2368fbc82575e941eb8fc715865e9420486cf091619543df91fd0ee211b4226972f02561d0c9bd46cf8bee17ac56243d787ae063424586550f7e03e43988fcd0d9e190c6d546cf81b21b3c59e4fcd831a036423685eb1fea2cf26d5c46d1d410f5e244848b043a19543df80f923fa1b7c6d584611f820f5a6d5c48b0caa1efc316846d1f9a45646d591691d413f3624586550f7e47f407c86df247e3f1e24586551f8b1efc7e0c0f90ca6122410e83369f7b432c5618bbd0c86401a7ddcc51250d1b3e2af86ce9f5f17d455543379ba6145c19b4dab8c865d6465e4c738c862d024b7c489250a165c3be81c918e50e3e85293d101b6033c1c7434392de0d0c665496f92de0d0c540496f868625bc83886430bd612243298dab2b1a61b445a88672b825ffc5704dab92de41c42f5864308c201e4226986d115622d483a886730ea5704bba875f0d5236ac9ad8b809b5736ac61d496fa1962e247d7862b190e506c8308a951d9e22ac400896e9f5f2e243158c87280e10245874f91a0e229aa1a1c343151e330c1a1862b1f225d449f680409f232c6c748ce911a2525beba88040918b18ac750914f089228c2364c5eb00811aa610e896e8b8735c48d84343868611b42e1844d0c5611b42499869025621943af888f2ea2010435481890afe17fc9258e928d5318acba888c500810d0e23683430b873e5c83843439f22122c236844d09262194447862b2ea201040dc98690ebe06242bf85ff0d5216b492592f1242a1b241a195e322f20f8c61b85c318e13e468658f909f2f190c315844d1f2d3e462368f910caa23141bb86431f4f401c56148c5843a03643288489118a39fa7cec65522d218147b64f919f223e74838496f8912194c4b791f89f3b190c225862d08da3e5e2f5914e9f23112c316846d0926418c42f8861152a1764b8f91f9032a2bfcb9785f7081255f27c4c62b2eb23252073c62d0896603206ac18127a2524c07380d50c220c1c123964f04113a8631698049d2317d4c2a406d843a3bbc03684428ddf11ec10e83bd0792128422192e529d505ceb56938d2dde05cc2188f670ddd385e10e848901f247f473f8e1723f139563b38799119a233c44a90752c4527261a8844f10be2724423968296674ffc0c18b3290d718ec4354d2b8bfe520a660c45f2c09272642e885f10aa41d4b0f45c5813e08044e440259a4231e401283410b8a4eec6608bbf197e114415c90bf04c21c749a34cc1804a0cfc1a08c8b277e311a5d2d20b0d0643ca012c0251a95245e229969e8daf1b5c8b643db83620f6a12ac46f22aa217442f906f047e245c11e41c58c665d62050c7431e51009669085c5004a419c64985c504aa009419e849510ba217c4258a95014234ac2368cc0814326948fc81951c3a008c3298489067a08745c68b6f0c7602845d281c5038222346c4872305e60b8c17791a3088600d41de8dea9a570954012849510ba171419e91f91c3a0654695957f035e39fc49c80fb1d22430438a8e549d232e345b784b9174934aeb2c8ac6804b009412a4cc1aa4655fc589425584aa0cf4ab28cc104a9349e31f93169983171483384470926217c83a8a9510ba4204166851f024a5b34bda8bbf28c2426c93c867d0e2e1c643b1803702ce0da442a80af019a1f8c3e088b70f860a1439a8311020e30a2377c02b021a588212ac6ef1a4e1efc649915904aa5acc5f34255888e124c43087d110ba41bc64f823d2d6630e466087670dea0952693c447084e) (q (ReplayFast.packedGroup 6 0x3f3423d90830682316c0da81af082652cc22d95cf043a39fc2c68ee90046387459a8799021624e4221817504263edc978838124ce5e844fe8ce881ab04ac036801719960cdc0f8847b2966010420985bd01aa556c4ac89d104b6190c23d86531cfe03ec0998a7f0bd64e74bd641338ad6197cc3088af01061fc43f78133018e31020f8ca7d26d22e0c19b8cdf018e158431481f120e2190c2f59051115222ac4258a950452089420f842102c6340c6688773281a03ec7d2819507660fd461e41f183e2320219bcce108f652cc020957f2532096c3168643066e29ec52c85eb0ee61bd41fa879b11aa223c7558658866f11648fc81af1cfe03ec3298d9f0caa15ac4e19481017e1c5431d857919fd096e3218a3316be2e042b585eb0ee618ac37a83f504b507c653e856b170618b4453401780da04ac2588ccb002e0364315818d161a31cc6e586cf0cb222ac86590751f19005e19b847b08b65e9410e865323f2065400b8341074a41ac25387990e660f8c58786550d9e2e246d588a9115a22542ec87d103e2020cb9294291876261c622425b8cb24e8c3cd4017990e196cbd28b8908aa18b473f847b08b60874ba48227017e058c31d825b002e0d5c70a906b2752485c70e855484b718ec73f810b0ca6116c23d821d1ba6096c28b93a9099a442cafc837d0aa63874253465b902223a48be4337af4a2e0c32a87bf08b20874244865301f20cdc7de44b180da12c4582865b0032332232dc06d096229e432a862b0ad62c142fb976111f622ac63e8a9520ea01e48338b7f28c2426c22c8227131e49e2258c4b100da196c50d856b0dc603645868b110d9e18a43218659115641d481d8f8c8dc7196c50d856b0caa40ec55c94c715e601e483886cf0c864d14345942f11561c543af8a951f0625c433e465b831a116c32a884306ee190c2f6903b131a18ac5c888a9115622b444a8a9520ea17643e889910ca6116c23d821d130e2e041ab865b2b0a1db437189a0930f18ec7e491f720aa15f40b1875f130e18924c6c65506ee2634534862b29b25d424c6c65506ee17b431586a917222654455484380f208cc2fb8a810ad6198445588af152a41d444186a9283649e433e9461213602fc0b187150ebe58ac4cc8c828d5323ec5b844b180da04ac53e8cc5161217dc25880410c86432c5c194130d523202258cb0914fa17dc03c88fb19010efe584801919bd04d62b8815480db04d48fc81952afe4fb40368d011a3e344c62785eb0de612c2188ce1d2d7104d60368f9900da0c4409a91f90ca6210c1a0845d0912129c1df83c929d6412ca988c4e877f01b418881352776210c2118655077d108e22e8422877f18ec8fc865309123acc867875b0a2e0efc347c68f2ca9210e0368c951a261e168be871d0aca1bcc853475b8ca6122431d8987219d0c46036812b1a150a8e252814b042504d63c282a300da04ac685845d2afe47e40d784890ca6367c73f821d12f235c4221897b02690a16142831080c3194c244821d0eb6119403090951b3e542c4ef897b045a110ca7592f710851e160368785151d074631681d08f0b01b43c28e7f01f615ac5cb97c31929229eade88a68f0b194c24482a300da04ac10e909523f206bc685845f0b1a110c4148360854701b458d878500da04ac151907116f222ac83a8a95031a01e432a8991172d0a8e151865313190a8e83382a28f0b01b4547806d16361e140368c95172e506c54a88ab1d211e16329806d02561e143568a888f0b04ac03686530f0a26363568b148f0b194c244806d05461e14036812b220e323a4b8c163017e26320efc97103ca077c74a432991964a846fc41db9b9e38640ed8dc680db0874244865300da0ca4ae794171cfe47e46cf873301f6042c1838175013e3f3422d84132106084c7748e1d0682179c2c68443166a3edc1378055070234344f592670c561cb4bd08e0113fa4fc432186591a5e1dcc4d94fb7873616647df4d0d84de01541c089eb24ce5e844fe8c6a966b139443d94ea8b1b39fc329848929ea4b9482c94ea865301b49f683290b1a55fc8fc8041032a2cd42f58a650dea12c454c4b35aafe104c59a4c918e2a324259ac0410c8647e40ca8e7f01f603542448653043a1954a8480b9166a18b42b598610106425c2c587030af2468259ac5eb16691636194858d00d9340e230840f1f7516369f6858c936709f423888a92102212cac589b2865301b419485bd89120d1c841432980da04ac9f680410c863b420e8c56b114d01b6244812b065201b423083a50b7a0d0483584a70e6607443cc8aed0dea3edc13e8b268f33194c2449213209653aa0e8d1f90912194c6cf81d102be44dc1f197272916087432a818d01ca18ec312898725c25d8c2a3853324e2179c38a875f000e53ac3b88799119e41d48c14b3597422ef45b586f5096116f603683a50b1b118432a87bf200d0e962308e7f0216194c244821d01b23f046818fc50f120d041358eff05fa1c9421e8eb529d6374c0c88533000e0e72036ce7f021647e4329821d00da16f4831845b002e0d5c20686a320d62234359836b2c66260415b82cb0e223ba40118e1d242e1dec2728d0d0a5216342cf92872e9e097c59a83a515f5418e0368b2e8b7b01b473f810b0912194c6cf91f9043a03640e1878901be418c597406d9cfe122410e85bd031a) (ReplayFast.packedGroup 6 0x1b40f780170dc60efa3e3d0e122f91e1e04f8a248dc71b8c15184131002301c5e78547933e3fa2151c47d21064f7c2ff81890546151a371cc211d2e4a6437146e791f628b2371c0790c5641e433088ab0afe18ec2ff90750f0e093a1dfc06d002e1b8c56c83bf0dce0364315864f0afe18ec868837d0cc222ac54a90750f0e19f484d81630ebe442c26584cd06fa198423e8fb917860d046c0976b13d65a4c5e646e781b24eec5ab43bf95b245f42fb83bf11cd1b8e06c8079219618ac3718acb169229142fb84590ad65d8431d88ab115e2f7c54a907511061bcc0468227213614440b1875f0986442a371c6e3142a45f4473888f1f5e293a371d4c716ad1b3e15c86e722f91b2e0c68b3c8d531164322943705ba1974881819c8cb752a483845e38ac20a1a2e9c2b92781151e32792b10afe18ec0c485ff222e17744358d890442151a2dec62b08ea1914a1b865d05ba22ac5d589e1152a11640ce44b1831a2b6a1f9d4d30cc5093e8be8b4882e32acc85f8aca820b0394180406d83de01b486583f30962352423a8645024a1134249885d10be21948378a951072223c11f8663296204140838bbd0c5a078c494971f02ae00dc0b887f50ff21f043f3824f229a033220fc62d08ea191416e94370cba018c08288ab20ea107a292c18d166112c60f783f300da432c25884750c8a04ac292862d03c6112cbe489290926157c42e885f20de2a5411f86632e3e04140838157006e217c31685e702e21fd43e089f70afe18ec3c3452588ea179c3228fa70c5612f49d5857f0312242c1eb44b1896217cc6a044b183de11d43228125175618b416e94370cba018c08288ab20ea278420fd0bf11110fce00b81ef2196304c74b846d16ae112c2498865077f223c1d2c66106fb159460d4225911e61b2036c04100f201b20f8c56b14a507be0188cca8347156c0a840d588e61914315865d05ba50dc45581a3152a2224056927880cb18ac8be8565269d00c601880d5002e2fc4322806503e252d41128459082618ac0f78c832f0215942f98c850cbe50bc1bb88aa83df104c31581ef115619742f98ce883df5cfc31590752e9607bc1bbc75f1fbd08963158b712e2e083a032c017006203545f88225031252d4838862b2ea222a483794cf115e220c4559075152a17ac209845b171211649b1822928c2426c1ab80bf0e2a1d7c61d8a7b2cae3354b158cd309860192112c017006203545f886450826116c31581d7296a08945b8898b14d211642b5865f115222ac8378a9526c60d5c63f8473097e067411f4225835a2a02107d4d90cb907c61a091e6833b018c365822681ab005c018949b01aa2fc4322862b03e2179c2f585f3044a118466e846f089a55bc11e823f2f02065407d81891d0606742079287041e09ac673809d13d106760eb819d06ee33aa0cec063089a2e1c66a89ad2eea067442f8a9511750dde2bf81892496334c3af85e2844b18ac66e846f2eb2320a0f8c62b13ea0892099c0ad111103565f8865501aa04cc2f590712a1904ce322862b0cba22a483788ab0266118483881f1081e4d6c850875f30f62e0a0f8d071299e01e45c08a8308523342099c64503e204ca06acbf101aa17ac0209071069219543df94e723b64fe43af8ffd1fe21c74640846f30d10356322862b0cba22ac83a818108c6035420793930ebe61d48c181330e36419c66f40d58c8a18ac32e88ab20ea45f4454906f01aa419c83894cf19a23fdc66a40d58c8a04cc06a8a68866f05d4109425b8826116c11e823f032a03ec1048e3d013a027c21e8fa12b6d0356b9897fb07e222d443380d483e311bc32288c50a4a1a22018c031199504ce315919122fa320206ac68919a100c600b803101aa432c8488ab90c5a005c56686450062116c32e88ab0266346458341338c5a005c56686450cba22ac54a891f08e60b74a1b819d034622ea06ac0d5031a2fc42fb93bb0c565d7c099834120d6335a0c7c40d0c9e1df44c041338bee1914315865d11565d7c22d813306ae10349b1833681ab03540c6870b159a2c3432194b10c5222a4455906f20ea533c58381f11f1a1c6c4d7894a81ab063c22d80d500f241c4367864306ee096c50d8ab90ad6527ca1788a911561d7c8378a95299e19f458381631e9d096e1bb818f01aa01e4367907108b6066412d8357081a61bc45588ad0bb24d8c51983f316bd096e12d8cd686ef063c06a90710c8601e43678acd148e2d2c2b597fb285e22ac456875f152a176433e8bc502c637eca238be881ab116c06a864503e217dc315986f2ebe22ac0998357081a4d8c3548a32831f31d406a8645031e07c650d81ad15e5063e06a86550bee063c0f8837704b604cca23875f0c56191432e98511156107c9bc425b833217dc46f41f18bee03540f8813320f2503cc3b41f184361a8c2cb927b21fd04ce73e8c7e81ab2b34523910717ad00c600b80d5026603641df80311622174c58641338caa1efc0928133059a03941128c751cae07c4566891f15721914237956f0cc608fc03180ad1112217c455980130da2c1c8ac86ce83e307c45f842258caa1efc3e38c3c82675e9412d813308de08940f183379cfa2dc212dcbeb161239f46404225838e2bca0f8c46f136904ce5668bd70c5624f2095c62b13e903561a586552ae901b632a950c802f005c06a806d1996)))) (q (q (ReplayFast.packedGroup 6 0x1c2c8c74171839e12fc0b885e3081614422f1c4bf02e206642f1491faa321ca246fc02710ee41ac0e78041219612fc0b885e303323af20b8c5f5115222ac837907502e2533c59345e38c8618ac32e88ad0bb222ac83a85e322fa37ec522487786c605ec86580270caa1efc48d8877094a1c0c05486550af241e479286611eae377445488ab056241bc54a907516d61a6c45d86452eca506c46f491b8caa15e483c8f1092170d9cae948778b2e0c8443b44bf8c8618ac2a6865d115222ac83790750d36533c25f819915c912fe25f8c5891bf285c52e915714851a6e8be8bc28cdb18b43148ac08b974bc42cd839a89935c6c2e5869b0cda132246ad2650b5d233626681912a4a58aa462cafd217e2b02453c4f3206d21fe18b8f8a8ebb184c9c8475baaa254da2cecddf1ec6141479c449d8caa15e483c8f60855b0ab41588ef31bd20514c1641df9c2256547f641db83be076a210c42126c6284a210d36320c10e1e2b58a9c86570d5c22d91311e81090e242821d048603e2013c02706c659f40bd4243a3fa0cac39c897e83a30d9c2c0875c804f195421085b306c605ec2428e7f022a045c2ce831903a2118c1c396f528aa5c9c01387be83a339fc1b1817b0b3a0c7c12181130caa15dc0c68dcb022e03ec21085b3090a08740e8887f06990746252833b03a23ecc24e92ff1ea1167632a824306c605ec73f81130aee06346e58f108ab35c9c8fc42438caa090c3df41d183a22ad2121d1f9084216cc1b1817b090a08741218e7f022a045c18c855884870d8c0bd8e7f0226090a2acc45b2a861a8cb93424386c605ec73f81172196090c08a845b084216cc242821d0caa129c83583e3226e3bbcb93859d22c621c43ad80992a861d7c3b6838d2bf2470419589eb2dfe1564b9296e516ba1fe63b893c68ebb1ea43ae83668e174d8c5b5442186c605ecbe7870b008241c4210845b06c605ec7fa88a70ff241e47b0811512de093446480a90e0621c44fe8fb314c22d9ca638c32849b15fc10e863b0d2e145c12648bb96ce42fc61948a78caa15e2438c32d2b9654b23fcc8710841074650b81d115bd1fbe19e82c108c2511237dc07f16691b8e1638fa0884310841b197cf02f5108621086551c26390a210c36302f6010432a87bf08411b3e2bf962c8843194424291fd0bee4212187c62b0dea17ac321877307ea1e6c46688cf11aa42044259075111e0c3c9b086590e7e10843d2467b8bd6107a32dc943144d05ee0f7801902f6005c8658ad908ea2b0c49b865a877f190c56b978108b20efa32bd4cf034e41bc45493452ea2182432b8d728cb717ac31586a88beb384c9a2419b88b63cc20bdc01902f607bc00b819a8bc745f45ed419b841e18ac5c8819b06ae116c455840d26c641d42f1818d18ea0d5c22d88ab081a4d8c5ab45e3849e0d5c31591b70ebe5d2c5f1419b8b66073c604819b0a570fdc288cecd1d7e129475e43bfa1962aca0bdc01903de005c0bd83bf09862cba271c5eb0255130e2368f96877f28bc2f6818d077e18ac6058b9116a222ac4578459152a41d4441822704521e943d18163017e1c543af962b1796130c607856501221bdc28844b795a6533c59043bfa0ce06320bdc0190c8607bc00b90cb02f60efc236844d0926217442f906f20ea05c410c94dd047a11b4226849310be2a5431597592f6a067455b43bf8c862be48138b2a82f718ac605817a85472be4bbc856b0abe2884bd28b2c841f18ac605417b972222ac45a907510ce45548be8bdc803307bc00b806d02f6083c838834123ce309c32282a30a3e00642af871b0d16432c56242a3984e1b2c8388125054645a4502841e841f005c036817b184e1914107851f077e1cb4020855f296222ac83a963b0e365eb423e8f5916fa420c0a493d0877f147c32280192c762c02107c01703de01b40bd8c27041e104c22d84b7197218ac36783bf017e4f445dc44b7997a12dc315841308b60efc5de420f802e01b40bd820f184d12de9dd8040841f1b2c1518cbd22d2083a1dfc455057211d410c90bf11ba239447388551076417c1a7914d21f2089a107c62d041d0a8e02093bb177905ee0f782a30c5212dc2f1864500da147c0bd847d0c9e20041df84e32106594c1a0830b88ea1914314855f2962338c45588af20ea1f4cbd6851f0e5a441438f896306163c0a271c0791236147c749907528c214aa25bc06d054607bc00b83bf096e147c0bd841308fa193c40090832ca60d04396871b0abe3d640a4814b1c9e1fbca768bc2896f01e42719657096d138e51693e1169112dea188a44877f01b4151851f02f6104c32d85f50a3e1cb432a855f0cf50a8e03684b7077e07bc271841308ea1914151862b0bfe06241068195047a41bcbd0912c8beb4ac40c093d1019e036c2688985013a0822271c3bf03de138c3158f6489c701b425b864f082619542bf863b0bfe06242d589f109c6445c83c85790d1a145c2cf86fb1b6a36943c98db6896f01b41df86e303de03649dd81250c9e17d41a08d810ff218ac23a82dd032a12dc453975f158624dc20f48a793a6107c5d047f98bce15fc31d89f309c715fc32789f109c62b84ae945f58ff22dec4cd85f5083d1fe632287f90bee210e8138b368ff318ac107c645041d1b8e37181ee8feb15fc92586a119611b8e03c862b12ce289c73e8a74877f) (q (ReplayFast.packedGroup 6 0x6541568e3f004e062410581950c5625ac69442ad889a416a121c28f004e0604209802d0be6303c14785e7004e00b40c083e30312090c2bf82ab892a217c83a98750ebe492c8b08c20851f090c01381810826195414742a38ac21832147c5ff1a850a2ea6788171132529a121c0270302104c20783e3005a1b2402086430486432c145828f0c561974454906f299e37f2147c64320410a2e315865d116a219cae08bdd2e322932137c04f2715090e3158041097e197445488b520de219c24a8c55299e2f2a0fec1fd1ce638620fec1fd202e3e7a0fec2ab1bee3ec20c8c3571ece06e40ba4181804e425c0fe802d004e19540c8929903024f44b17972d041207542ea80010e0615ec8218c88832307f42f3802d004e06242ff820900821c0c0c886430c56197445488ab20de41d434d94cf185e42fc5b141fd804e0d5c7b3847f0bce28640fe845b21061acc0dc880102ea0104104985d250e528c32192f10ed644441b38d970c5619744559075117646ac89391310c3a137a0fec65529ed06e6110869c8323474c8d5807d03aa47fc00992b4812716642e5402daf9e39fc32a802d2b3e009c04981d11cbe04540ba81fd037206440249321236907f601680931cbe009c08a81750caa567c32984850eaa07f4a8c92fd073648c43a8826e83fb55fc01341d183fa47e2049c02d004e1954049846327da39fc3df8242812739fc013828f0caa00b4acf81d10516483cae282d301260a8c2bf884e85470f8ca8c84e521da010415686550c56153415185e9099240c4266857281270e3404942ad8bd637c2151ca6118be30cca038b66851f009c0e88e7f022a045c19b428b86ae06dc2078f671f4a084c08a817483a3009ca4d80272afe1954016959f004e39fc08b811502ea194c2428ca303a20e6c91887510bfe09be3bf834d2b99074632a802d2b3e09bca8c82752c06009c73f952f0ca6121465187bf0e52090c0e88391119909be0138655005a567c0c8877504de0d9ca5041d18e5a19548218577069a410472d8e9283234ac4778410da15e2a7a063cc31185e60045ae402d890a009c209908312b6009c9dc94b3090a010422d9083043a0c241e88e7f23f203ec1928319063e1beca75897f2a32580c36c86c70e5208c40168643004e104c0eb8655018e410c2bb862b1e4a379c7ac8efd1d2622c4c3040c7804e4f7c209865520f2031c5b585791f65031e31686430cbe22ac22c907506ee1e8a02cc0c718ed009e02c836302f619542f2805906c605ec073833d02e20b04243811101b2372c639802707761a3439b9536804f06440868171004e19b432f88a9116a41bc43384b70516533cae08ae4832303640868171167a1494a5888b510ce5704577410d80b2039c1b1817b225605c4315833d08c2009c08880d91b9631cc32f88a9115641bc83a810d077e533c55e97ad164904368718ac481cf05c41b1817b00b219540c880e72176372c2c240e782e20164838802703a2064486586430cda5d4445488b520de219c25b828b299e043455e80e7143d0a2e8238ad083a301641b1817b067606440b88dcb0caa42620c8c05906c605ec0c881d121760bec6cc41d182e201648388027032201e40e7906703a23b342fa890d145222a483784b7085245fa0e8c2fb03230164838817108c20d8c0bd82c1004e11e4836833b21624cbc76b90692c6217d43d488a9115600048378191299e438c55e41918ee62b420b8c05906c605ec32a85e502e1044624395a508c20cf40888d81013105c61b1817b0caa05c43df8059090e56940c68461004e366404c811120e201e40e78ecd033245fa088c46105820cf407280d30fde0c0c78e8111005505c602c836302f6121cad2818d05820cec997906901d64d5c3d4873922be07443918b9c80b3009c02c818d0c5605c43219751115622d483a886703220a2c147868905450a3e02c818d0c56009c0b89751115641d4454906f0322533c147840d072a0a2e02c818d0c56009c0b89751115641d43968655118a1c6c1458059031a18ac01381712ea222ac83a8191115217ac83794cf051e0d5c1b1817b08b61034bd88420851f2c949da8af683232b5c9da8aca82e3063406c84b1167a2c04322963a82a321944479750821b11bc2398b2080b30d8c0bd810d1f3a05443818f7700b2179cb7d863b0d9e15fc14783931bd23bcc3f583a680b304340b8836302f605443818f77067e3e746cc97a5004e3db431d857f03220a3c6f4814b028a0ab4c168f331de6106c1d383572e76016489883890b5d0646315819111ce223c6df83a4851f366415882a9055e3ccc7848ef3063a21fa0c8c6f31175054678f810d82e20d8c0bd8655093a19543df836302f605c432a815122d20642069c2c7021a146406980bc83230cfc3028f12822304441ad41518afe18ec0b8836302f619543df833f23320a3c3b684cb0e06442c0c8817d07161b146c086970a3214ec299802b0222054225fc64312450a3e0e6828f22be242a24ed7b10f7d0cae243836706365472147c4870f521dd43ad41cd8e721de4ae94171893a0d8c0bd84870caa05c42f386c90afe193c36789f10f7e09d44f5891b094a02a4b9041718caa1efc43b80410c86432c013836302f6195422d88df094a0d640b883570d6612fc0e6832b0c0a362a0e6c1cd051e01c48d544bf8c56) (ReplayFast.packedGroup 6 0x6540db83070b825464266857d237e16ba1c9c02d08ce19543df8e16872306dcb2842fb85f647f21c6c63b0c4a146443543898c56190cbf28a3486ef15ac547435b87d61dcc4ee43118b06492a16ec2dd2afe4fb469c82dd2f9e005c9f6824506a20c442388bbd042e11449f188dd10aa0ae465e431185ba4fb4be78cf485bb5f3c16e80170c565e84185c6432fc90b7632191f91cfe042c183809f0912194c6cf82592f9e005c0d7802d01be133402b862b062205542ad97e4855b4d3442842ab92060102147c495051761c442f425b88d63402127c40126b1090e2f583eb11a10606a7592f72ce1031ebe78016805b06041b1802d0032005c063862b2ea222ac83a824f06c600b400c828b018e0d8c016801717c5031e1b1802d003217ac0634181a936009a063c62b004e526c1b1802d0032190c32e88b510ce22ac54a803108ea0b7445480c7004e075c0c0847506c6009c0eb8b7b08b206720c0cee30b79031e1b1802d003217ac3158363004e104c22d94b5005a00c423a81890032190c32e82dd115206540d3906f018e0aac71e843706ae5b3c25381450616096c69a40c786c600b400c86430cba22ac83a803108ea5ba4013845b296a075c063935b0ebe5d2c51888f50d51031e23a82dd034e5ba406388f90d51031e23a82dd2dd2069c51b40598bd65ba2016c0c7004e00b4a4d8b57004e0a3c400840f030218b4a4d8059018e00b4b9f835b048622ac156435b979e0c762039888855b5d44613428f8302016424580c7005a2f24c444181818e060202cc0c7004e00b402c93b918250a2e31688db2ea1071e5a494b517b9054646e88e720de417c1ad40d5952a0672063c62b004e031c207818901aa526c237831d02a2423442f907513ea179c350956a82a318ac0e38b7d16ba0544ae041c78c561134237864506c6009c0c481d7038e19742f3956b0ebe1e8c147837711b9071e315844d115222ac8378a950712198a063c0d508de071c06a8363004e0164a4d844d08de0c749dc864503ae18ac15680c70516198c2f3828f07125d445be438988de19140ce8910870f15945d8428b8c8a031c32e862d16ea0a2c5be40c7916a219cae080c681ab0c740138059277219143158387004e01649dc80d5081e11fca6c86550f7e009c0c48c310dea58747bb4387a002197218ec363004e526c0c481d70bfe200418e80d486ef0674c1d428f804e062454a881110be23a4b86987507c60a3a18ec44d08de191431582ad0cc61914237857f2f021a2442e885f20ea2a54c3a819d0ebe492c5db40d5804e0164a4d93b9024a035422b917d11ba239c82f8363004e4ee4315864520de075c5d5831d06b7067411e431d88e634a20ced06f043208fc129819c81ab326c5bb899301aa0bc62f98ca4855b41bc6b742ab842608242f3970a8453157c74e413388de116432282190cba502416e88ab00c62a54bda813304510a4e3ec88b48257191432e88ab04321164bda86a880b3009c0c4812b00b20aac71f84130bce55ac3af802d05260ab4322862b2e96239c44790790cbd0ab62f98a4e8557432c013818900b2179c09582930556191415684132ad61d7c315974b2442239c447865f0ace2ec2156c645175650442f9838685570a4c013818900b2179c095802d1826104cab5875f24422d5a149c059035b17cc6584181805a2f8a086c645035901668658059025606040168293021a0d8c013818908b6104cb1483570c56191432e88ab20ea075c8be862b146229b447a84730d51043631586450cba22ac83a8a9506c6009c0eb8a3911fa043484d86a90ebe11cc7ef840f15250a4e013862b145a2914526973f0826294412188ab1ac21972121d0751fbe1d7c1554059a19604ac0c0802d0526090c32280270312116c209962906ae18ac32e88a9115641bc83a805928265d2c3af956b0bfe0104a67891c80b31914315865d115622a483780270312116c209962906ae016423994cf05ba01040ca960e80b341d454a8b7524f2426c1bb8058848700b40c08027031204ac149841304860ab432180410bfe55ac3af92210dcd0ab6a0986e6848700b43158181004e04ac149841316925ff454a907524f20aac1bb82428527009c0c480830c560ab4322865d115622bc83a88830526115c3cf94132e961e945d48b650ebe1c54a378ba72c561be42b382f08527191432e88ab20ea2a541b1802703ae264c5bb86a90526426c2398ca70ebe37f42078fde855b2f745a8835328250aae84d974b169104ae8658181004e04ac2f382ad05561b240c4857f063a1b3c052864f0bb90c76237844d092617cc42f9075063a28c49da8a3c863b2a543158a3b2e3d0ab609585e7089a009c155846f0926217c83a85eb00820624315844d30a610a4bbd85670fea2eda155c12b0bce122c01680270d9206242bf95e117920aaa147c75f2ad504ae226812b0c56473c0168a43080e12544328d612f3104ae09582ad0082122c0c08027051e190418e85ff0afe3e1431d831fa87a029218ec02d0caa03d412187bf1cad0ab6321812b051f122c0c0802d0c56197445588b520ea219c24a83e31792280cc3a87150ebe15ac01383571ece020c01687f330c202fc07d82430dc605d41cd804725e200acae39744848744047c78be08303432c14785e7004e0604207841307c6090c32281890416))) (q (ReplayFast.packedGroup 6 0x9cc5cf8ba1070e157c31484a9093a01941eb8273173e0b041a082ad0abe11e45b58bbd27c61c6c37a81cd11ca54dc3e98fd8870f01941eb8273173e2e8424e806507ae2e7c2398bb708ba2e7c38080e515d60e1c07d9776893b01945cf849c895301941eb8b9f0e022e5a1ebc06522422eac1eb987d0952195455d8b568953019424ecac916ad10a683a97cc87af2e5c21483d709c600621ebc06502220f5c25e442980ca02e45ab42ad8c8a17ac1569088822f045c4354395904a0e520c8c40f032110862f88fc887f3036429243f38c7636221f2c45b0d650f4623d84ac85371d9c14d43cf90e24f721dfc0d90d950e9e23885d2874b117c7fa43938bce13ea1bac64d0a5d0616223818486e7372c02542fb81ba1fba17bc18d0cd908ce22f823285e35064ae7427388ba39e2138c645193d08d6315804a845307bc667404d859a01320b8c1d702e105ee1b1817a80330d8c00c403186c600c20c6c1d70319045610f858681e7111c17b40b99592005a032c04d196202e432280650c5a159432f88ab20ea43dc0268114817301340794065809a02e4a5a8b7a809b08a4032804d0c8a3dec3228eab2ef108a6381804d00ca191401687b30452344c11a954718d508d609280b9005a19548e293c323a24c2c98f884505e258ac2f38ce713da107a114c04d0c8a409a032c04d0c8a02e4a5a802d04524efcb8a806484532d845c9856505f5013611480b9296a013411a8785298e293a11acb530be61b9a114c0b9009a00b438182290f0a2fe411a8bcc845302e4a5a804d005a47149e1827104e64a84985931f0026003c34184d70b5a179c2ff91151b2e2d4c1148c18846b1bd411a42258be60892178c33f238a4f0c8e892a126164c7cb15813485474714a1f93c323a25aea11ac26121ea3ec2112c6f30aca1e544ce874480cb01945b340f5925e197206dc7030e0902e611280b905e2089401680b9191e4f8c473888f009a2f743228235194e18a49cd40b9846a089405c80db009a0e4a06dc0db0172089411a810d153d036e05c8225046a01346088a4d01920a8a05cc225046a195405c80f50e5a221205cc0b9046a060c91780db141e00b40268235044a0e94315837306e90e963158c111a1219143614393a0fa12a43068645019229321b9c6430c8a3052112c3a706e60e4c32282250c520efc1d2846f13c50efe1128114874f089411a8cb6874b197c2b08a7486e70e4c11280b930fa00b4226846f0c8a24448378183245e198c0ca8373192e195c2f58c8d203e0b741f184d1013a2cca1c9c22501e50a4e23596b2844b08941498225009a00b45fe93b511d2219cc048bd086e7060c2ff857f046248bc106820b0862033c04e85c4844b089411a80b9009a00b41b9846f23b61d7cc3443738c562fec8ed875f2b920f946034225817201340c183730726309c322822487270dcc1c982938c522d3a112c46f276a0a4c47385e704490e4e016804d06e62ff41bec6430c52157cbf24373846a013401683731142308a1b9c235009a00b449a84490c5617ac8e7435387f20dca149d3b50e422374a16906f07c60fca11ac04d06fa08d41a98ed0846b02e431f802d03060a4c327921b23b617fc2bf93f9046a46f421785df0f750a4e1c9864506fa010414985eb30d905be3fd816e872701340168bfd051f0ff4147438d9ac25de21bed4a501710cb6266805727864c7cb1542fb8dee1f1a16ec1b11c0506d66ad865e81eb17cc69f40b9817232a407a864501725de42b28d40835b4224429835a81eb02e40268c12817302e407a81ac822f08841c640f5817203d447685f3176104560168c9481eb02e42f9804d183503ce0268be2817302e44fa862d05260e1c33040b9809a0df433088b510ce12541fe804d005a22d44338495080e2f1a026c04d05ba045ca5980410caa15dc82180f3043a0b7432981171cfe122407a9509017219542bb904323f2005c65181f90b163d7474f836f1e4903d602691f9035e0b74a598117296a03d4abf84890ca600b432a83d10aee410c0c381b505f638140e88755022a25b217dc72d19f506d673f8489043a59ec251832506323f74a75404d8912194c16e804d1ca606d4026c04d0ca600b432a8393096618f40c1909507a24ffc02785ad0b521604a8a959e822b55fc1e89519009246fc2d640f38bd63d52026c2dd022e194c2448ca303a239fc32a85730ca6087401690430e5a1efc17d904101f2045474998152cea336472d858b01e601348014117822e47e40d786530912367c73f957f29660b741ca821d005a1954196838d0c3e0e941e891c12d322e94a759059123d0e9630f8187099a16b435c85790a9d0cb68fc863b0912194c16e821d0caa07e4196955d2b0618942c585890af2499a196c11723f207e4329848919460744a5986fb05ba010473f957f0c7600b432a83d10af2133419690592a3246fc39488d4865b19542bc9079005a53ac19683251c161c0c4fe8c570486312a08bc2dd0ca612241ca93ed022d0e569ff874d2b050bee1a485790f7e3f8a08bc2dd20f2045a0dbd5c7222d045e08b81b585f600b423382dd23f2122410e83cf2bc9045e17d802d08ce122408b91f9043a06dc0da83cf2a32110c8df82c704b2183c1834117805a0b7402082fb0c56190c2f38e7f0cb2045408b88a904b222548fc87710c76) (q (ReplayFast.packedGroup 6 0x7fc10380011d863e6c2dd92511e8d08be0428101021a0ddc03c80410c8618ac32f88ab115e1f4c115c33b08ba11f4871816916c21cc486941b580f2010419d845d1492287432b9345150e22acbf090e307110436086802d020208bc115818d036a3254a638b96845f00b40808a8e821b0404117802d192a04345fe422f805a0ddc1c68a6a844f01940168af5143a043456741b59cfe18fc3fe91f8820306d411a8100836b083c08081b500ca240c02083a5158601943b3922115fd04060da8101041e089a0dac22f041e089c2b581a3836a19140d141b58c5606d2113c065144d07ce208961507b639dc0d8c2c1067611744a78d811e0d05a6160833b0ec904d6016806515ea2c64567915b143902160d881d7031a05ec04293bb026a005c0f78b97024a17dc5fe89c5083d04d609a81b1031a02149dd85f708064f8c3b388e30fa21e743798bb082cb25845ab4135acbe06c2042c1b1010a005c11a80850362005c080c18d12060104119965f147d021611f81ef0362075c0bd818d0c5604d412185f70ad623ec3308bd9115e22b483887d30bb2190cb478085020254f40b181f3178d04062fb856b0cc222ac54a89570c562d3485c868b285e089c93c87190e2e1d840b4816501822162042c08502022802121c5f72dd104d652481351cfa3e4211fc1b1045f08bc11ac56b039908be9f188e7111e61bc52941cdafd64f8a0d8c1b1039a005c1b1822f046a031c2118b40846b073400b820f036108be0e6801706c606c422e847d006255fc0f8d1f9035e194c6cf8e7f043a25e46b8844312f6158c1c841cd839a05ec3158b1b27c6239c4478ad90c8a038432f41cda96a06c40e6822f03dd073631581b1039a07c42b5828716ad07c60d881cd006218ac03c80410c8611642b5865f11562a5483a82272136058c3af89030c56259c5fe94470c56259c5e8830f181107360188a3f0c5600c403c80410c8611640e681f10cbe22ac54a9075044e426c0b1875f045e2924a238a4b061e290a117c031041f01e415541cd8062241c33d41b1841e194c35681b100ca00b445c820f002e0734561821715fe031c8be82b911ba4cac5a0941d164d07360e680651586531c513422b80ca08960168b1a841f068c03281cd0c8a210a0e6c06515fd06c60328b0e8347019456c419d8cb6226a09ac20f149104ce8e8930b045d04ae0d88f92818f031c315864300625f94070c565166d0366018818d01b20384322812b077e009c4ba8b1c825706340188027026600c401380e10c8a06344819781025622e2099c903163104ae2f591131d95038601880e1031a036456d864315ae009c4ba8ace81c35f3c09588f10062063405c80d918e603844ba83be825700c401380d9031a04d4be7818d006202e40998031031a02e406c8447046a31cc1b98931025504d656b8adb06fa2b3a099cb2d06fa0fe2095c97516190386018818d06e6036463982f72fc902e60bd8017159d02deae4841480db1054109404d860e36ba018c03100ca01b402687011a2601940268701067a117405c864501c218b486190e311ce22ac82f865f016e156c05f8155013e3dfa026c0b90256350432280e10c5a01340eb8125089611bc0998d6f02a241bc84d86630f2225dc0ce412b839a02e60328ac9183501b605c80e10062075c092806d0e0604ac032834108fa117425382730c8a0384316813508ea430c46e88e720de417c447823f016e197c07d80bf034504d61128c3f0ece17fc2bf88a30dea5c947b984af22f101b602681cd03de04d44ec8d07083e17ac036413583de1914c0385eb0032270412a412b83de04ac2f58134825711d4316812a839b61f46a041358032344a06ac0d510bd02e60188065026a0d0422e827308fa129c38180b92a622f3205cc3e301c218b403280b91cfe47e49f6810f035e44dc0fd822504a205542ad90c30ece2374471884b105e1f441858d3118da0d441d74135806203840328135017207bc5fc8c0f08da3a8403641358062195455d8c0f039a2fb207ac7a90bbd00c6018848700ca195407a82730e021c0c09a80e50aca15c4b49413588ba0b0419e894f05fa04d4b3492a513ca365a07ac6550f7e2752018c0310e0601941a091948063038431681d70be603d41b1806d00620c3445588b520ea219c1158475025508ae032836301721184070822b21361d7c9ad8bcb061e300a115c0e1089611b424940f58be603840928fcd0456601c07a81ef137a107a07ac0e10c5a17cc32280f4845717cc55588ab20ea08ac8618bf6845722d4433892f22aa07ba112cceb0486334a0e6c46d051659da09ad5fd029903861eb8065068219540e6822b2776038409a41cd80ca0f5c13982ad070e157c0e693e30e3623943e9936d16c507361c38629055a0d441f581cd0ece4f8c9b788dd11c6058c425882f0fa20ebc5b541cd855a0e1c3148363039a0f5c5bf876704861c6c47188e517161f443e9822517090e1e03283d704e62e841c382ad00ca0f5c22e834106a211c41f5862b08a61d9c9f1824326de23744718163109620bc42487d1277a097c1d78b69093a039410c964d05f90ebe23886f504fa5d7415983af0bce12a6041938e893b2d1ca598b6c870f0ab40e6806507ae09cc5c0876727c60fac47187d12e2e575c5c242ad87ae01941a0847d21062e5a0e6c06507ae) (ReplayFast.packedGroup 6 0x300c4af871d277e57b41a883eb0ee64eb421382bb11ba238c472884b10921f4c1d983b1277a06a40d096b10512098c46140fd8c8e34a41f58773034e422472a884d0bde41d443990f70c5e3512079c0610e9a15d2039d43520b6218c0ca87f1040900f6074934b0c72018411181d701e603f40c1860322424ffc84580bf069a04cc039803c81ff18bc85b403d87fa114c01e80e717c25b045e140fd81d203f4301908a81fb03cc074845300c2180c890834d00e603f49df8c6281fb30c4b608ca680e708c421993ff05ba11fcb5680730f524d5a01ec2190c8e11bc839943520b63b7474c80ff01fa21740cf8253007a05ba079c0e9269644840868113148a0ff43b393ad0e3a41949f780f2822703a4890810d21aa11bc1fe876714ae4e5c37a900b10c23a4c3e8860330ca01ca086ca6f277e297a074d4b500c902e6229848f2156182c4e44065802e1efc0908ab080c3019403080b927e6332a05cc0610012018405c806127e60194074810d089a01645fe410d80c24fcc0328d0a81d301849f98065151d018600b806500c208a40808a8480c303a473f91f900c24a649e8894d0b85018600b80e90912194c0328a9100c232649f083951a39040600b826881d352d403290cb002e343c00b844d1522016460040c78c72193446987d7092d01961b180651cfe194c244806127fe0e542e140b98912193472940b5802e2202032c0b50c064ffc05f8065224202e432583fd018e2f5c073c71d20ca4eb2063c3fd0ece02fc229918b018e218443980d98fa2034e2f795d6818f0ff4229846d231607ac42f862f10724ecc5f040b9817201942378647016a18e422981830c064ffc8dd80bf0ab6124c42e886320de1fc411e84a9026d02e605c8065148e11b4b599121148902e605a864b00ca180c890848b069211bc8058e9310e617bc78940b5802e0194ab2801709161efc09096b303d629dc3178fff155901ce9ff823103060b7407481bb041601cc7304079802e040c67b406580ca002403c912119024efc61e407980ca00246098065001201e408180650c720d8c32581830c0644849ff91bb069202d44398541023e16b47438e8521d6140474440b586921cb4ac38e8b010b1c7438d8ca680f3019403c800914f901e6032800908a644849ff8a6f017e0ae441e93ac80cb005c0328121296a1efa032c017296a2a8a02cc64728a100c600b8121154500b600b8d4a804f5f3454b401780f2005c01380311c8d0066230840f037206441ab92871ece229200bc019010a02d400b825b1f11005e00b8019010a01643158065016a00c406c8225005a044c7d280d312124a140e0836b01ce037c5c888ab152a41d4501987522fa1c543af8b7320ae058c349402d8c562ff42379759005902d60328017010a006405a8fc7010a121c0898fa501720b0419e832f00fa5444bfc873102264a149bf94c510c621943e9888f0e96525c49640b985820cf4089832f00fa00c40638b1d0392544205ac0650062021402c801916362ff40f18b9680cb01e47234059802e021402c80652f9e2ff2032c08500b20364693801908de3e2202cc05900ca021400c822506ee5cba02cc019002e0214838864300b2419c0c680b9016a0a0c58c40b985062fea02cd07120ce00642378643010a18ac2269781301a2a32016caf503c62dca00cc08500f2342a00bc085005a00c40bd801717fa02140f78019005a00c40bd80590c8a269a02cc031163500b600c8085002e00b40b88059124a292202cc645005a006404281ef00b2040c3744059805a02140b88a8e805b02140f78019005a02e403284c320e100b6042801903de00b48388919198607ba016c645005a019457a8927143900660428079003200c40bd8d0a803302140f7801700f200640b88bf710262a2200cc085002e01e46098019020218b404281ef00b201e45504019810a01e400c907100ca2c52080c10100f22eac042801720ce089a080c085002e07bc09a807920e23fe49a288a920de2a84ace8c1281c323b412a4085810a01e432a89830ee2567c04293e3080623a4433896100f21254609408581c20a3c04240e18062083c9f188e910ce5a740328085965e01e604280790062036419f97cf2776038422e80e502220404086862b163605948718b4d12d22e3a0b2c81517fa61dc680410d821a021403c80d927765f3c0b280e1010a01e419f80d901ca0b0422e83030e2a18b4228953f28490436042807901b203840728101067e360422e847d0582110c1a782fd04be0c0c38a93bb006218ac0d18abd07d6114c08641a380f200c406c808501c20cfc07282c108ba0c0c38a81011b0211f4221834f05fa097c59383eb08a218ac086c7670f4d040623e81b10e720a42073c02d1a3d0386016807901c20214be78031044a2ff473e8c9481c301e406c808527765f3c01880e701c2597c0b240e7839a01e404297cf034501e6042847d021a01e40738653020242c438095a5255e15641694101821a039c329845d08fa134c0428101021a01e4020864306ee117419d862b0cbe22ac8718b9681cf043404281b50e02039a0dac10106ee043403c8041036a17b433088af0fa622ac0c6808520ce08aa0dac10106ee043403c8041010a06d41178b1b02020ddc042810d067601e423e865520ce5f4c88685770bd605a47aa87390f52))))) (q (q (q (ReplayFast.packedGroup 6 0x432222c4310db9108e0fd85c4883f1134863437785423c1490286b10d6a3de479f852125d20c36437888706ed00fe280803f113a0c321fccf630b6e3d2a1f9cef51baa5c9415089eb0d6e3b721f5c56f07e5005e00b956487bf005c6ae4025802e0092025c01700950f7600b979687af005c90c43bf802e5b321d8c01719750ebe00b8b28874b005c6f6439f802e548a1cac01711210e4e00b8adc8723005c581438d802e2a6a1c4c01719150e1e00b8bf486fb005c5894377802e15b21b9c01715450d6e00b8d58861f005c556430d802e17ea185c01719b50bde00b8d048577005c69942ad802e3552155c017183d0a4e00b8b5a8523005c612428f802e3032145c01718010a2600b8c98850f005c68e4285802e2a42141c017163d09be00b8b4484d3005c5634265802e29da131c01717cd096e00b8cbe84ab005c6564243802e2bc211fc01718f508d600b8c528467005c6234231802e30e2117c01717a908ae00b8c5c844f005c5dd4225802e2e6a107c0171481081600b8b6e83ff005c53341ef802e31ba0f5c0171415078e00b8bbe83c3005c69d41cd802e2ac20e3c017145506e600b8cf2836b005c5c641b1802e33da0d4c0171685068e00b8c288343005c690418d802e354a0c2c0171551060600b8d1682f7005c6764171802e32d20b7d3ff03060b7430180cf128a1e1c105416d9bd226e47b641678c96271a0b2c2c12d2e1f520a8c639214a00c209bc7792bbd04ce41091f8824f121c97d4089802e31e202fce9b1b5a3cbc2cc81d703a6472c02483de8067005c7938dd71d7e08440f0804a805f4bb488f8dd71e52143479385051e424bb48d5802f0266399a017d1ab1dee375c794850d1e4e1414790850b1e4a4bb4019802f104d00ce366805f1b060a2496d83091e5a1b8493584dd0e76003c32786852ed500be6c187e5227600bc76f8033026e022479582cd0a7e510c35d92d50e56164c00787090a7100bebb792f1227a3914166851f024e00bcbc641379b0600cc13280891c8a0b340a4889f009e15042e641339dee0e7c37297870b36000475f83dd15ce08248b341078c72524a07fc633089a462492e89212182217442f87630ed21c5c38d908104a62a5433e816702da0da442a80af019a1f8c3e087c3116e041c39a828481e7005c138844d23122174129825519f2005c323844d20b646240d2885d10be22248378c9d29b9035e6779329184102e631b889680db005c03680b901ae348c5e083fd218623a4433918911ee30acbe78cf881af02e403682cd01ae03cc86688ed17fd03ce5cc90d516b102e603680b901aa03cc866801721aa2d6a079c017180223b45cd40b980da0b3405c80d7a6964ca48fc858d035e119c73f8489043a110cb688180817301b405c90cd00da02e41fe864b089223042b796b308de1d9c06b40b9817223b45fe40b98c960b34460856f172a60545c980b92769034e03d887a80db005c03683fd01a603cc5e090c301aa23a46158867231103ce03680d301e64ca49a587ed0c9a596407f40f387fa1d9c09990c311c6239447487d10fa6219c0c2918917e6121c32580f30c065e74379856f0f2e308c3b8871b0f761cc440f413396b2192c23780ff83d618bc0998bb881b316d4c01800081a701b406c80d5002e0ff406990c311d2219c8c48c2881a7005c5ad8017176a005c237876707fa034c46b886713450366036876707fa036486188dd11c623a442587d110ce061406980f326964ca48fc81951066334a079c3fd218623a4433918918350366325806d01b24ca43b383fd118215bc09b846d01e503663b383fd088e04d42b780ff01af035c5a980d911c503fe3b383fd08de03fc2f786f30f3a233c46b907510ce5a049cb8b6881ff03fc5d74137970a2e1c2f786f3263a5f32079d00b0e362eda06ad7cf157501b668f801700da32645cd80d517de300206ac1d70c8e03cc06a406d972e04dc0a8934b0a86180c73f810b0282096403641518c9a230209bc1350ade2ff4319844d03ae11bc32380d502a2101cbd68c4c826b192c46041338ade230206ac46f0c66112c8c4905b01aa217206bd38716a900c606b8031007a010431c86010afe4ffca1e921b141d04860df85970efa1782089cf130f1a3c5206bc03d01ae0102074c0e91f6a4024809878b209d03a63af8783201241243c890148063448401e80410f7e4fb400b812101d200c206bc18323b64ffc2ff93f904de5ab410589ef01ae2612086c0171ba231ba07ece1f072603f436a84ff205503f628590248063005c0188121152229dc52a846f0ece203a079c0171926343c2008c6681d3005c54883fd1545039e00b812080c3005c37a8c5c807b432c074800901ce03cc83380610e9a00f407e8bfd192a3e0443187d32b62344a07ec03d151d03ce01e8d0a81cf03a431c85750c0646ea05cd0772db101ce3268954807b00f400480e8807b00f407486390c96060c301912104624ffc8dd8445017e156c07980fd07fa1d9c086807301ce11ac3ef80b92156218431787d117c20d6c43940e787fa039c5ed407387fa191c039410d821a292c1498a44821b1d9c1fe864708de04343b981a72112395442685ef20ea21cc749916e821b1d9c1fe880f14d903f607486390c0646ec079864b007a4ffc05f8231088a448430180610612088c3b380fd038e) (ReplayFast.packedGroup 6 0x4fb4abf88c92f9e0134089821d08b6420c3cc83411dd23874049858d1f7e27f4221838124ce05fa082c113009a194c2448e7f23f2367c08581af0f0e03540828413066d041646491f9035e39fc085878712265f3cabf93ed020a084c02987990991041601288c901aa09148fc81af1cfe042c3c3891327da55fcbe784890ca6087425087990992015402781550ae214c429f853d020a18942c682d8848b5f3c4ed417f8aba0d6a0bcd6290425044e0268e7f021647e40d787871192193430188c11c3a1c0cb5381131faa14347eb411389ee13e47f2404d831a09a46a0804d031a19342448d9f23f2044c59b81af02fe13444694113831a4ca40898733009a39fc08591f904d219340bc804b27da06bc3c3806d0c06230484b8e1d2dee1c0c60b8c6a82f301340c6864d0ade230459b4113809a06349a58b36809b044c12b818d022601342368bb108120e3412241139a5e11340c6804d0c9a12246cf88ef10be41d40898bb10c724ddc0bc83cd99620e669d68d1282270fbc0c6804d08da39fc089824592a232c2089c1130216043c07d838d031a0134236826923f20654319983722aa43149d5885d10be1c6c3af8a950cfa058c1cc84b918d2091462543998216043c6968cfd048b091405c4113831a013423681430c664eac78f86710e06044a1c6c18d12121934240824903822364085836b2696013459b863308da60dc8aa90c52756217c38a871b0ebe2a5433e8163071a0d5c23089fe871b0fac688436f8e3a115c23583ef218d05fe2a1864d0c72173c0bf893930610cae38d862f07d90c6e4e5895c84d342ccbb993290f7a60fc13489db0baa50748d6814312ca0f4216bc34108ba3bfc1d142698f7a09a470e8166809b01343de804d0c6a42cc32693230cee050c134d3292f7e452491d983e81af2e149bb8c82809b4ca402680d719c101360269329161d035e99480d719d1091623080e524ce13341b595b7122a0e6206bc2450812193431a91f90df639fc2449329043a035c3dc91fd29e619dc33a92f70dbe1dfca158141079216244fc40d7848a47e437d82690de61c0c326979d23f21bec11b8f571e96157427384f301ae3cec6f084cd23d109a637985f90c9a39fc2448671028213043558f62848b013412282691cfe042c10e864d2652507431a91df0afe17f43e7856f1c3a1a5c464924f1d7614742ed868521da3f9c20485f919ce427c1e58b8484d339fc085821d0c9a4ca402682450c6a477c2bf85fd0ade387434b88c9249e337475d851d0bb617e47f3868521d90916459804a809b01343268237118215bc06b404d8a3e47e40d78e7f02161e1c994804d27da150c9a5864d13b61ef446082590c06091470e813d04260f8c6708ecf171201b44a88451190d08b679790eb1e5107fe3ac91f2832306c40c881ff0676096c16b8101045a0a0ca6394b5044908b6134822d21cd0b5e134833f0116075c20580a91bad0a1608094c704cb4efc11241ff83620644134833b03fe090c080823504621c7420187672cdd07fe0d8833b04620644a5a94c70409071e10f89cf079a0f6a0c8c1b105ae0cfc19d826503fe09a4116831b09460cac9df840b050a06440e3432b83fe0fd41c6431b867e0b5c0ff8269067e4f24200828485af0cfc19d826503fe0b5c9df828485b359cc22142d7867e0cec1328457045a09a416c839b0ebe07fc16b845b250e0e343d088e311ca1f443e986f50f2e1d1c3b887730e620c6a16cc33f05b206240e342d985b2116c19f81ff05ae364c19d826504d208b4943839b071a1d7c37a84570f42238c3b687d106561e5c82a87710637574c55742d9867e0b5c0b190cb09390b5e19f833b087d06460c8928684d30cfc19d84a501ce099438e833f094a039c0ff84790dea3ddcb0d86b11ef908b619f833b08f208b425280e703fe10fc6c9826927861af49e78f8b001e0c6418d84d284d309940ff92f104be12dc16b82d8845b0cec11682692d7a0ec2134c36f01ce0cec11693c309464c2c95084b104d24f0c6c792a126164c2411883911c020824af78317006909a6b0292a126124f0c12f82691c0246cc1024269a786363cb0292a1261657bc18b8035298e0824134436f86760cfc1b7843f8e3a09921b7c22d067e0a140ff833b263e4a84985930927863804af78317087e406c75b836f20a510fe6c784a3096200d410481c6845b0cfc080822d05b3432c107422d867e040419d826503fe08b4978825f05af1c74a3088e510761f4c16c964b017e0c3c2a9855b26d90b4e10e83192c260b4a116c10106761af419f8715289e08b49e7800f03fe364c08d84d2845b11e422d8da1087e08b419d96fd0d7a1c5412f833f043a105c25f944f289a554493f86a3069e135c0ff8265041e0e3422a946111ba2394425883b05ae109c8fc94eb032a1dc41fa83b289af135c12d44c38dea130a26bd1b323f2194ca75877f20b217540e9826889a711e420b84bf2aa20ce435191fe8987429ca3044bf8d06564a25ecd771abe07646bc44b784ca0a149df81fe8967181c9bc44b183ca129478b41e59e56378c0f28ea4895b14b442d968086e704041b944a99e0a0aa46f2444585764ef40c0403988c2110caa1803901ba111224ec10121ca083a11fc787041106b60868c17047e08bc11a81ad045511462308eff04d64c54ba344478992)) (q (ReplayFast.packedGroup 6 0x106a02ac1db065a620c20e40218ade44f40a4814b003a4ddc00b805502be014c9888591099e18d4342816d0cd20cb4182843508c218940c980210a3901562b7913d0292052c017801d26ee005c19e805520ba133c31a86b50d7e028433a93230c32073c2d59449141a11841fa83968143133c35f95570c6a417489e8669014202e483d81ce8173074c0f590b481431644397832d31050156007805323c647940e983c9022a49ba017c017043a19340178149028615bc46c8247227a07ac240905d0c6a5c9c2fe857f249d00be050802f00aa193410e80170682041420d841d0b621204230835700a656141ce851d0b3d028673f8341002e4ddc00e813f1036043c082802f00aa193410e833d0b3618d42cc85890e065c243128ae30a3a33643468709053207946f580a0805f132c072864d01720f840a7810b002e0d0401783ed083500be00b93770172166c072864d07c261643818055003a0cf41a081fd25ee1ea41838deb04662b8c3b7802f0f0108ce2cc839a805f2b8c5b5816b005e312a0fed1f9091218dc072864d01720f840a7810f30b21c0c02a801d26ee005c19e834129d64b4475a829d05a237acbc590cf0a6e0794a608ae301430284627816b16d50286756873d1d5d0156326821d05da0b7c1758055254a18d48d283e1029e042c08784892a85007600b804b0c6e15bc0fe82ef01ca155431182df0682090400b804b0ade18dc0fe8aed0e060d0400b82ef00964acc072833d254a0b7c2aa8623003a3cf41198f7509560282119cf031ede0a9c79541fd8e060d0400b804b01ca15bc0fe917525660b8c11982418836007420e4233802e012c2b7863701ca07f42a8833d26ee0f4428c92b304822bb417982e322ea08cc1c68297008a10a40c9801b248d10a619e801d087d0a5e025856f0c6e1544576861b0c3e10a414b9287087f3cf414f42978ede1a3c4468297053d10a6be0804a871b053ca318dea8483005c025856f03fa18dc07285510c360f4411991f90912008c4f5804d2f0e02da0fec017009615bc07281fd0c9a02e41f0814f06820cf48fc824102161c0c576838d07db13342d8438daca60e321f0c13f24c6091a0fec7030466005c025856f01ca0cf41a081fd0c962bb41c6888d09060fb40a78deb1b3a10741ab801d2a260b0c3bd8daf07c10fb61a0801703fa012c2b7827115da0e3409f85990bfa166c084829f28f61074a90801c871b106c14f41fd802e012c2b7863701ca0cf479e838d07da608c2aa861d05c60bcc1e08aed03fa01243f5438d867a005c02580e50ade3cf418392d1046609c4333838789061c9a183c8bf1dce053a138c56f0da108ce00b804b0ade039434386830e4a14a20f5c42f22b9079e35d859b03ca3ca43a18f2483bb1074025859b099e2b8c57385fd23c502de05b89fd118e3b620ecc4610b32510c2cd913d2a2d06fe3818ebf1e521bcc60241878852217a0c1cebf267246aa0afcdc302be07640f38ec482bf377c0ee8dc881e71134ae140db9bc23d5c27f8f3a816f27f405b84ff09ce38a205bce2109e6408a043c5d124ea007a02bc3dd1ad9005e19e8341059a015c30183dd0e0600943df94a9005a36ec30185ff024a024c00b8087036a0e1c119840701e5021e30185ff034607ac0f1827101c1015e02b8189004a18d49c180570312060c01280b701b60d04036864b11823504381855b0dee021c4dd8d4681b7015c0c48183068202dc0368c62816f015c06d8189068202da06dc0570312009431a8183030e0e3419e83410422057c036857f037a06fc14a87030b4e37ac06d8c6b0b4a1c0c0c484c904d71a3c894415f80ae06240c18341004a18d48dd856f2376156c6a280878e362eac2618c6280af0cdc18380571c3a469202bc38d066e0c1c0af80dd001e004442b833d0682048c0a7856f04d6015c95280870b521d4c36040578416084c02b843f0b5612748758450893b06fc20a44519c5a01b41e28dd118c510fe2bf858f1c5a1c0c1fac3c90de109ae00780110246082c109801308c209ac207870303aa0a5499186490afe03d41968305249e362c6c68d7d1aee357c4a39290865b110474643078c6a0cda0afc15f066d06ee381832c82bf192c9cc97a3071a2304381814302924e6410588570682187c310815f0b0215fc7c3930500560c1c0dd807d087e11841fa443f871a082c0af88c10292050c30f8f87005606ec109834108290fd610983e32dee0fd418295210b3e13246e88c6d179a317c62b88ff16cd0fd6171905d1ebe1324c0f8dd1000231b43b98c5687db185445e43eb8c2a3e8a1edcba327d50f4631b963f273100d601a93c4871b0cdc0a58134866f1c0c1a0832d8f7e0f747bb42d98586034405e851b1e010b5e04e809f028e05044fd87868397100cb2441158c6a192c93591290b2e1a343bc811529d6072c04b42c58c9610e416082c5199a4bea134d3f32f4a012a0fccc512a42080a0e8c767035f1134b86905b0966217a083c463260e041c73f854923f1044e2379658820b042c73f40df828239fa06ace7f0216122416b87888127041402681130ca6122473f91f9119207446cf8ca3021606bc0fc89130126009406a84a708ba09a406f832c84d315c40bf83b10e5a055481a8e31009e13b48144093af9e044c55d8e7f0216244c08291f903f2194c2448ca303a2) (q (ReplayFast.packedGroup 6 0x2572019d7cf0066522c5d280f88067008401291f92f9e194c23d8033082e12fc5d293c32b0253ac01a8da7119500d673f91f909421bbc1d1877e806700840128e7f021611ec3298d9f23f25f3c10e845d094e519c6d3802f03820dac1e483bd04a21eec1738dc1182e3d7c34780df00920114933402f81261062010c47b0ca600bc12d800300421bd46d38f1480435f3c010802f04b6000c06a87992a61008e0018691182d008622d8e7f021647e4be7865320d6515420683e500063874774802305964b9490b89810e2200848d7903d07620a92017c8f103c600cc01781e080675f3c0d88e7f01f65b1484083a7011100be01797cf036100be85f88e510761c74166821d229a097c73f802f004a008c044840d0d460f9490b8df4805f55fc0d48e7f23f241acbdf81a10dde100c78540219ff6008480c8743202100867fd80210e82403a010c73f1ff5007e00e84f11c65007600280170a0e13bc71440178a161424453400b85a20f62002ce252062143427b903280070cdc38180050016192c1a0833d002e007401080030e6200bc019840b003d00ce0178035000a05140058341002e007401080031a8210140194035800a0514325800b067a0084001873125a24acc0508725070e53ea019cd4d076e0b8c1c182411e4a1d04794401f803e107420d83570b2e120c44691eb0f7636a43bd82410a1e544c171951a805f00140a2800b0682005c00e802118d6318c0178c7108120edc1718f5f09c236a41208616805f00140a2800b0682005c00e8021256645d417182410812007e7928f2909fa3c82002c0030e620084005864b000a007c6354005802e0cf41a08005012a3cf40a78483064e1eea00fc6f301b5002e1a0833d002e007401080030e62052c2b78703001631ac6cb85f90b3a19c42e8801e8017192c002800b24be474a005c64b000a0b7c175800b108200d4017848307a61eea017c64b0816019c338803280171074a338241071612f2002cdd123560bbc16f841d083609041368713070d000e3258021003a005c19e8341024a0014001800b18d600bc01d8f7100c6015435b8eed061a4b4a02acd9113d610e41208d568077156c00b833d06820b34092955722da3634082924d1ede148404a83071c9a00ec353886f0fce03340568e71027e374402a91aa8017002c017cf3f0dae3cea005c4ff09ce002caab802f22da3782017d16d24da3d2a005cf711bca49247a64003800a0cf4166805b09fa02e4001806b18d5000e27e8125028a00bc728800300164422035cd9109fa156c19e81251bca12a403582b11dda3cb417682df05d60f0479e40b989fa31ac2ad86eb09fa02e419e9557020a49346a68e4b0a420bb46f182af1dd504160728307014102e619e955700420514773810918d63534050c021002e0d04959917505c60bbc120829e812b005c1a0814505c20bb48e98d7b0481016e00280211e7e00849bb833d068202540508dd900b6317c5b38c3f08da1d0c31990c481430cf4aab855b024a051477381091df235349599459072a3cd204ac50b09e237649368f34800b192c010833d000a361479f8f372aae052c8b68dd91e76016c635850d1b2e3ce44d592750b8e19aca15854a80b7361415782b105523b8479081051df1001601080a100b60cf4aab800522da3d5a002c0050a0a13ac6ee926d1e8d001619e9557059a049405c8e49060e00ec77e8109290e21bc43a87e70fc2033400280ad1cda04fc6ee82a90129042628f924d076d02e61668125028a0bb409d8ddd1dca39b4157887c80b702842b7833d2aae4bdc0a5916d024a05240a1805b017239ea082c2df05d60f049c440b98a0a366c2808d5f24ea1b846ef97850e1a03c202dd16d1bc23934738805b0a06366c05c8f6280b745b46f0805b059a35342938f6f05de52146508dd128d902e62fe9274814304947ad814b0292050c2b78de51ca239d405085050e063dc2050c05b059a35342938f7905de3bb4a3682a1055e3c149048f7080d70ddc1578f7080c714842918f7905ea3942017c13f028a052c0928f5b1ca239d4017803b0a4602b476480cd00c61f8c3f3867f0f8100be0928145027e01c47288e750076148c05680cd0fc61f9c8bd886f1d023dc492491431e0a3d34273901c804300bc32580212f39017e30992aa80ab0b7c120402f81420084017801d002e0d0405c8145027e01242cc87eb0c6a477c2cd805f0836107402a82ef05be44f42aa86230481017e381859b0092029c03a859900be11849c9806b08163dd40c18f291e4613c4602406b837e1024624405f8e0601240538075254a2b8c08481051e4a3ca47918ef700be3afc278806b10390416381829e8173028400e8017068218d42cd85990b1202e489e81050836015420e4105ae122b8c57340b98b12166c01091df0c6a0284017801d002e0cf41a080e50996053c0b38703097a199c31289f3304e1464a3180b908362b9c6e2840908162f2462f8c6503321bcc6e640b989060b44504893a81430084017801d002e0cf41a092630b361c0c8ef81cf23c602842cc913d099e015420e8ae303cd02860728e2f029d01562308706804300bc00e8017068205242b780210ce201542fe91e303b2451a02ac0210cca15bc2cc866b0ce205240a5802f003a005c1a0859b227a162402a82f30d7607741cd839d06ae) (ReplayFast.packedGroup 6 0x36e22684092f963542068c6370ade490a055c47b0c9a087431b87bd2c4e1f2a04ac5fd10e501aebc184ce80bb533c15540238d7e04b42cf8517099d0076145806b0525004e00e805d0112008c009810f012a068437a8f1521d65e9a04ac1cd0322129419d80950516262417b40518dea034a00ec05d0112008c8908013082200740558597008201440c8870301a1034e3b3822c81a3073459184010516040c37a811f1ce101460e6805101a21bd42008fca81a30734112828b0452595c08186f52b3a0a1c744881502322a54a2e93710cfa49e495292b902c602fcb154051a1d60ed4112828b0452595cace8287102a41d4a2e9461254a5994028979e8157043c009808900ba11dc00e87af039a047c06d955713d61bd4738401d8112004c0e6810f082211dc02e802308ba0cec160801d01561ce43d480d103e6590c2bb91b90989034639c82c1067611746c0897306ce1c8c35e857923725a8a055c47702d1007619d845d2cce4754358801c80bb55fc02e833b0046004c23d845d03e1017623d8089021e11748f884a70ca639fc3aa83cf0155008e009801f82020732009c00323ce004c23e80228027007c10082070112004c95284af0b59004e00f870304e6004ca7d800322f1007e0098021021e126c139800308ba007c02e80e502a6039406880030246006c06982ff1b024c32069c0d1024601ec09e93dd01ca037400182e901a6555c3818fdb02fe0432069c7030221017600182fd02aa053418082c327ba048c03d805d1e8614fc38181ad0bfe111a02ec3010e4a15c200fc013004209cc001912108ba007c0a68f6904ee3c747b483bf056e0174102822b07be08d41178459218611cc87e405dacc64bacb92401f802609cc952810f0936000c22e80dd01a2590417282770d0e1a0caab801f0c32184430e844306fe16ba00fc7bb0efe261400f83612f71007e4118b3a80270084087849b04e6000c22e82c1003e0454009830301ba09dc34195370f521ebcb3380030582037413b86832a6e4a9402e821f00360264a88815d027a47bc06980b70556060415d86d30559017600182c104ee1a0ca9b86db19e1004e001845d04f24dc435e8d8102aa004c007809906c22eb4b39869500ba5fca08ac2c100060bf417f80e5261e3d7c6c095372422493467886bb02ee16b400d85ff23fe06b200fc2c104e6000c00f4111821a133c05b410f81ce52540e640ab88fa12941f9407d88b61f6a031c0890342098412d403f83ae399c7378e691ce2080401f8e5c8073044424382fb2b4a26a4bfb873707760b04001846105b200e4031810b015601f45db8bab16d62e84226846b065501f608580ab05f6121cad289a90582000c197811108c20b6401c807d1f4a018c08a810f1a89045617d84872b4a26a4001811108c25fdc0b280bf2dcd043e22c800308c2189c87195be82170bec24395a51352000c08884612fee059405f810b2dce0d6a085c2fb090e56944d481112fee1cdc1dd81e28073360401c410988b226c42474105a3f201dc73f40db80f2068a05dc0bb0885032614588f10449015602a80c911e20a4205cc1d7044605ac212401fabfa027c09c8f7e803b4814bf94017813a108a002c005003a005c00f8e2681571ef404940a18ade154c2cd8eda81274c9423c833f0636016e19f805b0f7a3c7a02dc33f014202ac0508093265e11e419f910d2f620f1cb43805b01724a8438185948143024cbd8833f0f5204141e384112fe6036c050805b04ca2dea082c33f1e16041419f847907c6129c21980630156024c3d48e1b06620f5416e8259047d0416bd880ef81de100c200824281df08d4205828281bf0a2c11783ff0725024ec1f809281ab43ac78d40cb8de61bd462540b983be4c2467240938196024c20897b1067e11fc06a84a10172036e111805b01b60a0c9df839081b7597c14486f50e3a3c54acb8f1681ab032c111809308225ec419f87b5265e016c06a965f05121c749eb954f1fe10356025828307220a8cb2e40cbb07e032c13d97b1040a09949978b7a8197024cbd8833f08fe1284050820504ca2dec05cc2c100c6360404c903f07820d74508833081430cfc1af93bb19820ec4396825b0342222c0444093867e02ac40380930f7a096c9df8088812b1bd43b384010459024e19f80ab0f7a5ec40d0406bacbe0e4a033c71d0e3630d2031c47f26f9016e1188243040a591c11a405580aa0c3c065820e80ab03240628226808b072477d40358ece0602019c021005a00cc2368035038a011201ac1e3219600d2019c03500665f3c1c48055036a0e3cbd2837d037218bc1b7818b06150156be7803307120714be78033071200d4010839f05e20e94c4440458066096a01ac0212f9e00cc02a805b008a0e441c48255051211b4c1b8b7b0b7e0ec4396803480b74fb402ac055008b1c7401097cf006652845d2804480ab0154010803311c20a2412a806d16f6127c1c84055806600841d8872d008b00940774035804a3c5a019c003004255d2017c7671fdd008601080888047000c86d40219cfe47e4329847b0042009401d803508ba129c01194eb079200ba011c47b0042009432991f91cfe00ec01a80332f9e555c8b6802304ee011cb92403ba24e22fc3dd4035806a00840128703065100d601a802123f239fc377802e806b008401297bf048a)))) (q (q (ReplayFast.packedGroup 6 0x2ec4226849310be306c0c98039089a2ec402c8072815b180c0c640598c8e016448080e08073063401c80ad0d5e4ff493940ad891606340a88b371836102424a885d20de01ccb9e8041154e102424a885d20de11b40c6810304ba08e434c8d2e8073122c0c68151166e122c0c68031018e00e40398409092a217442f906f20ce02bc0878bde8073419c01c83490159031e245818d02a201cc2368031009610240638155020e39fc09983493051031e0258409092a2174837818d015f5cf42fe8040815b19c478f4073806233a201cc21b0c9618dc24480c72aba560c5034031890e0634039855b0c9600c401c80ad0e3a1a2443187d3042a581c3a44073806208dc01c82cd00e6054c5d84073806211bc01c818d2996217c83a8839091601cc0a882cd090e112459b89330e3a0f340cb81111a5d02b6056862f1a9902b6018846f2eb200e2039c18d0c9601cc05688c1009502b60c691df031a02b41f183f11a5e02bc0b980f2815f063406d8030815b01cc0c6864b006208dc01c8449286a217483788c116720454a678d2e80e70634039864b006200e4224956d015a21cc0eb818d006208dc01c85fd1266045460240ad831a477c6a74073806211bc01c94cb2dda217a018c039006201cc0c680ad176207a40e28c1908d615bc079817701ba2b52056c18d015a23a4433849507fa10241348bf8815b4ed49d68c192f4a2fe2039c039031a00c424384490916293c38e8119298e2b545d8949d10ba217c44a883920ea4eb43d2918717f2181c304875f02221ec46978421183900c60c68039265201cc5d8818d020e122c01890a9092a217c83a839880e7063401c9329298e06340e2988908d61024697934b144500e6658803900e602b45d882d5069e02bc237848b031a04940a8844d0dda124c42e885f20de211c6a682d508ca086c0c684870c960b04a9e80ed02b60394a8e8a0d019a1c8c09b804081cb058c1a790a901ca1d9c68940e5ad6a344a057c48b031a04940a88ad5089a527442f884720ea5f3460c953d01da058c20494e7275d02b60568073183502b60c68039024a01cc05780412fa2217483794cf015903362379499299e34bc085801915d102bebe8818d10da217a01cc073031a00e40578a4f26ee2f7a057c03908de32c4226849305aa0d3c0c693772242288c42f884720ea5f34552953d01da058c20494e715161d9cb5a403980e602bc42f90bd1762112c0c68073019a2f7c01c848d1a5e02b406e95c915a903365d8844b286a048c01cc039215200e40c6848b00da18049fd840702424dfa057cbb100e62a9c10b8487015e00e416080cd01fe11bc07240ff80e6121c83a80af00720b0406697cd08960634688856f026a21b40b48b1681cb596c07f40cd800641d4be68847152a063460c8bf90ade039409a8ad4815f048c5ef40738612063410e932900e629c426c8bb1089a085c0c18a8b217657dc697834f08d6600442e885f10aa2a5483a92790cfa5f34a308037015e1c5c3f480cc8307063486e885f0fbe34bc9a5965f144501ce0c6864d043a060c5d88cb1219a01cc85d934b162e595ca4e8d1110be2a5483a92790cfa518484d80bf02c61c543af962b29ae132c2634073976243340c6848526521934697846b07e26004c2d885d1096062ca0b8073049201040ca8773076600041a795192bee46fc4058d1083172ec48668d2f08d60fc4c00885f20ea2174425818d265219340c58193808221b40c6418b85821dcc68995f703160d3c996804b192251820c5c4852b4a57dca7c869e8307063426c8cb082ff075c69781cf180a5f120bbd3eb0c02184c31b8e6b183105b63b38b168217101c0b6810b003d05b669790bb04362ec40b6918910be11fcad2801910da036a0b6cd2f2176086c5d8844b08fe569400c82c104060aac56a84050922217c43680ac82d355b468a415f8c3619d20aec44d2f9605563768c1882a7048c60d414d85a60c64a2a9726827b1ef499241398f7a066a096c1f9083503ce697804d015a03ca091c8ed196103ce1d0812301e62ec4476800c81e72ecc4768cb2815b34bc091811509164484056806d0006103cb0080f3176633ac13f893e81e72ec4166800c815b34bc08a9121059a048c0208bb1001b18cc323846f04321134ae886ed092603cc86293ab10ba217c38b906f04a62a5411e9279034a067c0568037001a22243e487c500b20afc28a8835106e1d3c1b483548247045460e8123025a4ddc01e412d824604545a9812d219a2fe2096c44d081e0d5c230936310be45542498bed08d258040e38018824704545ef812317be2cfc5a9831d1799048e08a848b0232293c0b7806c823304940a894c716a5045606d8c1a8223086c1ab84632a72539a087d0750e3a5aa43058839089a11b415c93b7122e02fca738bf881cb11341fd89a516a6086ca9e846501da058c22182fd069e5aba06ec0dd16a603945ef8003179a0436381953081cb265c85f40dda6ee2f7c38e949d10be20e442390752f9a30649c697a502c62fe41a98bcc81b7036c06e80e50dfe11bc42e885f20de41d4b9e97cd1766353c9bb8cb32f4a1c748058d1481cb11bc55f826926ee2c5cb598afa81bb01049ec8b3681b7036c0208b372e7a41bc42e97d081b711bc0e28633024a036c4958b3915f6191c0018d8101c22c2c85d90b7162d) (q (ReplayFast.packedGroup 6 0x3368bc8c2c807f081c381818309c2447c03a926b0b6608dc1f190d91f5600fc07680cc8307060c7a58f63022a3cea066c0e11d5245e40668a58830b45e4b7f8c2c80d701240354183830604b40ad8f3483073d2408c8f388303184c5d19321121d05fe1258a3882f701240bbc6352f4503f6324805f302e03f20afc61502bd05ce4d485a2819f03541038270804719240119364802f03540a882010c72125c21888d3040e051c067805f002d05b6100820703f603540b0864d049212146b8920282c3193412484372406027c0a0893900be05820b4c3f91d8d035606a84110375035606a81cd0376104c0128013011205a40b9870302d905ce10082070b5a027404f82952a1e57ec23c86831c36133c188878682db4a84012917882d302240dd801308264a8406a81cd0d1e57ec01290eb22f1035606a812502d205b406a841482db04941b940d5824a52d4209801325420734044820101ce12940b982890dea05b474c8f1506e203520b9c1cd02e30a14044416d8dea1c0c7ca41698916073408084148063140c018415d8a0a00c20adc5010061023e047803082ab15a4018415389fe00c20a6c4fd006104de2f78030826b13e4018413389ee00c2096c4f50061048e2788030824313b4018411989d600c208ac4e9006104462738030821f1434018410b8df200c206ec5ff01b903fe1fe81d081fb18041ed400b8906002a079c8f1016901b6245806c81db193c09b401b80363ac204bd1e30e5d008e31a8649012e15fc83d86e50b5244a4007802281cb11647f990be81c30d14001834a81bb15fc76a91ed0366045a06dc0e7039901de03b940081b303644a040d7a10e1892066cbd10206310a046c08d0061032e2048a9e818f00c43798f768187084c0e9804a8183130401840b78e0602be7608030815b1bcc01840a581fa00c204ac04700ea47ac32480ad012a118405280a727324ac416c802a815b19c4300981a812b13843418314812300c47478f4480bb04040d0405b9a6e34f202cc09100610016002803080af02dc018404d899200c201cc0bf21fe015201ac5f900610066ad28018806300c401a8d40806f51ccb444035831a025401a803900ba477a01ac18d0c6a025485997730c9a11ec02b8035006e2ec402d88730cfa058c026805908b602b4aae814d0f7a272a056c47b043a162c1a14059815a013401a8b1715161c0c62580cb00b102b601b8bb100ae19f40c680950c9a016c43985e7006a05ac3b390c311c61f441d58ae880b700d4025818d012a015c01b8bb1134a016a026c04d012b02b402b80371762269404a8d12815b00d40c68095162e00dc5d8983f0ee205b486188e30fa2093c57440ab81a2012a04ac09503361ef40c64095831a02ac3de8d2f012a00d499181f7008102ae3de80932669025602b818d006a00dc5d88ad5134a2fe43de80950126066c99a4095831a00d456a8057006e2ec44d28bf90cfa058cc1f91490dbe11f422d9279017e116452782f9018a30645ef809506ae10343bb94a32a262f34054840b0116359204ad83f22921b7c3de864b006a2b5431a845b012a1dac3ba875702ce073c2d785ab266e401425e8fe0812b293c01a863523e61c8c83d85fd0d9e028c4a781b70046047c1d44057831a1ef40c69323012a02ac40888e900ae2fe422d818d307e452436f847d006e2ec485f8bdf058a36644bf40ab8156015c404906f1a263544a67819b1a5d02ae991818c812b015c0c6805b80b61ef40b3805d809a15d202dc7bd0c9a21cc689845b033602aa02bc81111d200dc8618bb0806b04f402b80350f7a00dc5d884592966016c6978095009a0ab438e90bf039a237447280c5109620ec9db82db0322109c2158dff23f206040ca89cc806b016c6978037176211643de82ab012a11cc38e90bf298e368c46e88e3030a41bc424805d055a00d420993b902f6151c0f740359a5e00dc5d88217030200d42228351059d0256009817080b71ef401b8bb1002605c422a8217217e531c38e957f11ba23940c290e5055620ec02d816302f611d415c914d10aa097c1b2807d030100de01b8009031901ce914819080b302a40458de0806f3504018c037009a00c402c97cd11d2219c8aa824b17d901666a68059089a2ec40c680370ade0134245807308da124c42f81c51962000c09a8b3710da0454692841b1e1501660c68037009a00c411197a500b2035c5f690d5198d01660c6803726ee1134236849310be41d41e640398c96025201bc07308da00e4226849310be2ec40c6886d031a01642458037166e045420d817e806f00c4039846d0072113424988630fa6217c83a8bb1217e426c54a9279017e19f40b194610e2a0634056875f006e217410b8253015e087438b87150d4a1d7c3b0962b249613343ae855b042a5a3c8fe80f929e61a04398870f2c061f34869874b22ee1e343c78fad201a3fac96483c2815f122410e86370c9658ac7f096a4815b01cc236803100721134249885f20ea2ec484d875f152a19f40b190c3217e0164376818d0916012c6578d11081221b4020834b02ba04b413f405980e611b401c8bb1089a124c42f8a950dda41d442e884b2102063432580ad00b212249a5941710f2092446c8d2f00822a940ca80fb07e21dcc93c909b28c21d8415e83b30772030406186a505010166039846d0072) (ReplayFast.packedGroup 6 0xdec893820a81cf1c0c06a40b7800602ec396814b007e105438180b700ce060c8e193051bde374206ac0ad1c72411409990388177002c31a91bb001502de05b8e351c46056c71c40b7816e40b4087902e816f05740189044802b02ec31240118096004400a800b0c0602740a5912f016d033e025807f8c06002a00ac00b0096180c025821100220314061815903aa01fc71680152a32133c067401584220314061815903aa01fc38180cf01aa030a008c00b0096031401f86490c020384074814b0292050c10881b3002a004416380e702e5005630080c3037a0052074d1df0015039e30f815f00de03d4243833881ab169407440d1807e038203ed46111ca1f4c03e40c5807e5f3c0704085807e000c042408d811a3772058cddf025a376a047cde101a2377a032cf451eda00c46f44045811e011479d81111e9501160a681231e6900b60328045001600b43df8f1900da103c7e78088815702b409b879a808b0e9402287bf1c8101560b5805c808b007c00595748073098c38e82630072064402282630572432c145844f05b620ec47290cb05164eb41314045901a0a4a01cc125018a00e4149402f84c61c7401782630e3a113c3af87a111ca20ec02280bf276e02aa022c2630e3a015472c80c50089015613181250522015438f8e5927c202ae0c8826306c608bc8e896b6808b43fc149401d839a040400e4043835200de0f1965f0341001e0e680070ca612246cf8e7f00d6010c075804f2b0603b405880f3043a15fc01b88c9211e020a003c1cd016a4fb40e691f90ca612246cf80e7043a007c022863b1ba6146412694050af2381491b80a32216607400394ea808b47e40e1941d27da39fc0e680e7043a06442518309025220a40224099815a3c52047cf471e6e04647ab4029835202ac5138029043a023c57f80d50132201a06ac04b0c6e1ef406a8948811f002456190bf00122b0c06288e50fe242cc07d81550262023c576402981561ef401440d58c9618dc10e848930b203e48fe86df2d36189490585892b06155a04cc2c108ba60fc04c83c303fd00a60ce804b0c6e192c33a81270ba200a433b8d99022e01040e780d51d99045e2e486970a62045a014c64b009618dc33b86750052475c3bb811d1fc2132c6c0836728d6196c6ba411d8c9600a48ac9275022f02a406740e58a62168206acb27034e2b62068c15b1bb1033e3818082812738dc71d812d1c5500f601e8040811b3d5c0ae8f368107020c6ec8de10232376a041c0831e7604847a54083826a057479a406b8162467c4eb811c80d319246e9403f807e1c74041800300d21cb400587bd0dea1c0c826403f80d2000c65b800b00121c6c04186f50016000c01f93cd11ca1f4c03540838006002c3de806900ce589203ec0ad0e8d01ae8a487310e8d01a6068800a80af023c0468242806725f40974025802e3c2a00cc47f0031002e00581910375002e01290cb00060c24070845b00d6104c0c4870300660d5c695847726064d6c034807d2c52528c0bc8e3d25e6444412f80570106002c8939581130212fc7b5857080170d5c22d95b91ac6002c3d58e150e22162a019c30901c20094035841303121c0c001845b06b2432c01983bf2d9e033c049857f0bfe193c84b8f8502f204fc0a2809f0f0e045c21e89e72e1d033e118822b040a020c238825f2bea0392049c29f000600941ac818900664bc404982091c5a075492b95ad00fe38041c0805707620524ae397aa8127000c1ac8189029604fc0a292fd0f0e60b4b14876d2e6a23ca035c30901c200cc001806b01260f8c2528499019e0f5c0e78510819f0c242bf80890e06033c31d83dd1b7a1a5c32793d30a2e51dc3db40cf87621cb4bd740938e0600cc18480e100d6024c044899f075e0a7c8d5800302960514a3c982d07621bf2049c3d7039e024c1d785108127073c1eb822b0a56090a041c23126920812035c02501c201ac1f2860507ba3d8ca47813704dd01ae070818f004901a61ab92f125064a1a01fc45908ae2dea011c4492f95005e00b80d503f6081c0119149129249b4309890e8047005c06a8207004618dc4a4402381aa005c011803f082247cc8a487bd01264bda01fc0d5307e005a011c01701aa1ef4103867901a9005e06a81fb040e080400b920302c205b4ab940178e06005c06a81fb040e08041f181d7010602b46c68ea31ec63b1c011813717a630540ab95c110c6218478a88310fa2038415a82b3061201a40d5806902ae1ffc40187f7105650e43cb83ad0519005e381806b01aa081c100801700be05ec31b86730c96035200bc0d5002e192c0a0401780d6012497a9441007e005c06a82070402027406781470296133c89e83012dfe05dc34186bf0c3e160c3c38173017a0a64a90917900da30c20a0c20701aa00fc03585750c6e19d40fd91eb008203640b485310a82012473192f52882005c26581810c4a5e4c21a94bd0281060626587a9008218840c0840f0f5a0614978838506f24b1404c8ea92de6042c5af85b9187506160a08461297906069528415028253441c3406b8e0600fc10391eb030500fe06a8649040e080401f806b019e3e1494d4141869a5bfc8bc8c36807f081c0fd80d5030203f43818649030601d4a38932124d6447c270940b0d06365401f809f019e05040a582d706663aa496a82750309))) (q (ReplayFast.packedGroup 6 0x7c0c8803b007a117c4788195136e375c06f810308ea2064019403f88060fdc17b403d801252d402b403b894a036a01cc03900760494bec403b846a1d9c0069119046100e6092845f021a003483380db0026012c252801501de022c4db8dd6805f117c416402d819200e40174029ab1e073200ac22323f212940c88309000607341a3801f20ce004c077804b0a220054014822f00a20322014c1030332399c0208ea7117e165a00ac0ef04460c241eb899f002a065c17b806101a50056117828f07ce0322006c00300e500060008a5100522a340068a9f039a4fa4025845b008e2a5c0cb86350059003601e83a1002a28f40008a5111da298c203803b001a2aba01ec015147a00045288a9707e223fc557803b802a28f4225800114a250d442f886d039900560148a8d039a4fcc02584630c72086c0008a510c9600f454b835709064f64557857f002900a60148a9f000229440e6803b147a0544025803d152e4f6407f8699155d00ee0008a510052044c54f40298052012c022965f147900a609e81cc8003013454b941d155e00fc546803b009607340008a9f11e228f420187670be200a2026c03f151a00ec02583e906a2000454f88f1147a05acb22403f839a000454f90b3008e116c54b91490f7a4cdc216832514fe298c37a827d0e063f0a01dc00100a62a7a000c1cd00022a5c9a5804b00762a34083804d147900ee0e68001152e4d2c0258489007e597c539837514790006244846b00aa18cc8fc819500022a344df804b282e010486195991065000601d8001009500ee0e68055120a217c436803b008101560e68a3d00aa29448fc81071cfe2084546803f14e5015651e803d80aa010401e93d90095015624583a1039a054402d804b032e06bc07f875f0f622a3201dc055152e0fbc01d4055a7b22944026d65f151a0d5c10e848b0196120cc448a732176314453f926908da042201dc5f108b211ac3b9937b0dea298a000c1cd219628f431984890c9a0874a0b88d9269601340298603031247e40828041152e29cc54f846108d61dcc1f890c11242497400087150ebe02fca8c85ad21da298c01d94bd25361c14962972480a7254c0e6404d839a01344a98a9e809b07342449417007a28f49a58a9708d60fc44a8403fad66122c0e6846b152e4d2c02580cb039a1c7486693ad05361f7451e402db07e1ef44a4804d244a3b32014c7f9307d0086016802111e2078ca0e957f00520734b2f805c805b00b412b803e809b1ef499940478272073200ac01501ad011600481cc807f03cc0e6402380aa078a008c133025a04546ea8f1511d63c32005c4e10d0647ac0a380750006011c97e8277014e0254958860102be0b5a002c0450ce2060a001c03f009a008c002800b0006125442f9075217e2ef2001c003000a008c65e400b807e001401180c5000600445f2846f0dda002c65c4011807e0134865803f000a008c24a885f20ea0044be6800b1a3500461b6803e8017002c325821b0c6a0014001856f2dde038c9c68271140e10bc050859b00ca145c008403f800a00fc0118d48806b02b47b1400580a6001401a80ad1125017e0a98f3a80a717f4005404d88120012011c04d0046031401f8c12804701340298023018a2d5a029c04d0006001420480c531122f8a026c00527b20344026803f0006014c38e8ca880a7002c325803f000a518447187d100fa1cc426f8c630ee2102c055404d807e2eac011c04d00a6432c002805f009a008c01f8d0a80471024011404d80be432c002803f000601349ec8c8e809b017c0028403001617c401f800327b21d9c22980ad0f3a233c83a96810f420134653405fa196002c00285f1018a000c02f840900da2f643b380ad0f3a233c83a9681230e32dc026c715009901b68658053018a2ff202fc03f018a432c5fb800317ba014e00285f1015a5ea2008d8130089001600580110c060012008c011007e2cba008c00300222bfa026d38d01c60282008c01111da002c026826915850136008846f2d662c6a008c0c515b1003e982820a800b002c138803f0006012c008805f019e01fc38180050296050c07095c900da003c042804d223e014a026c04d20ba0352029d34324ea4c1441f400f88fe003c897804d238a35fc02980c3078a024c06a806f0101024e35d809b059102066558c31026e37c2037c06f010237c408582611f5204cc6f940818e3e3182027cd8b1b0a00c404740058016477c040807f00061c0c0a280a5009e03dc05980052e8604ec068847f10f6470c19c4081807e038400583eb00fe00fc0018093029e005c233808081271c0c09f80a5000a002c8ef8868810311fc0a785a3038e1e1a03fc16f001501be38f8d0880bf0044005804b00de180c04e814b028a04fc005800300be0fac03f878702ea04aa03fc40f06ae02f42d18439086658a40fa920680df012c008840f019e425a033d30501810046025807f0021019693a93430f75004600880e9007e002c00181430296004407086490096019433780670afe01ba033c487009615fc07a8081067210cc22082c701ad0196381872d26be184c03780651ba2019c7be4065a5e20192037c649246a01bc48740118022002c025803f000602ec0a580e10e5a02dc9788869082a1c0c07380671af63744190831701d63db404981331ea503ae33484870f76) (q (ReplayFast.packedGroup 6 0x2a62004c01d000a001cabf8009004e23a4433800f150e4e5c52e4009803a0fc4002800107960074003957f0916018c0028001146e11ac38d800c800f00742458063001200742458005000e0002004c01d000a00040f48a750c625f3447488672b8212d48aa8009002242dc52d4011803a290a004c01d0012006452c400d803a0014000862f07e2107a004c01d14b90016015848b00420014004800d008a1c0c009868f006d003600680168013005400580090042008a004c015003a133400280210056122c00585310a82021c0728625245e160c00d88c909aa1c0c1a48009002253f200dc01d0056001401c8a74802f1c0c00a8183003e121c032400da3d60202002c703000a003401086f0801b00740108005001a2abc00a800d0016008c00b91eb009a14c42cf826700e2036200bc0150016008c00d8183009e005a00dc0150016008c03280310876005e2c792dc801b005400e804701ba3b5401f926b00361eec21d802e800b005400287790e06008400580291d6a132c01b4005802a0014381802100164d0c02691bd0052008c00787a90a624b442cf800d009d001600b87030009005e9a1804500a6132c75a4005802a00cc010800b00521ea4968800500aa003600a801d004200ac245803f155e0134265853f00920e1c03a805b001a005cb4a4005803a008402880050042015201cc01d14a623b451f402b8072007455040138056004c03740538e06031a024c04929f9007e00e801e809f014c027812d026a35a2029cdb91ad604cc6d9404f9b62043c6b3404d8042060a00bc017200900e601080528067008403c4005802e00149d04025815a0554ba940118e0600cc01c8024800b07d4002400782fe28b2002c005000647aa002c04d0066001c02b80110aea000c020870302d2001403f80e5009d015e01980610e06015a003c033000d015e8f580ae80a7002c035404f802e083201dc187092900e678987931e29003e02980330312003c00b8038801f0624019820b001e1c0c0278053099a00b401e801100ae00ec06e4057a60a0156039807c801f1c0c0198189005a015c02a8017001e3db47bb812d1ea501560298189006600e2029c703031200cc037805323d600b40368619000a00a2029c033031201bc033820a809f00742ba802d006600f201fc01300a5006e381801a807300741098049274100de03b80308037004c052804f030601bc015857f005a00e43128535006e01ec00d8ed52ed2004c0c1911f003a00fc8339501085e10cc3d48339003f0d2400f4037802601141358182805701143b5857f002600b40be818913e21b3c01c801d01461c0c0c1802b009e1892015c5170a3203c426d802a80431c0c009801d006e00cc0548083015a378402a802100b9015602f808c806f02b401b8703004201540aa8f5680ab015400e803314ca01645134055803a1c0c01980a9015a378201bc055006e02147f080878e0602b46c64085803a15d203cc00b00790026004807881030204381800481031c0c0484009810204cc00440819c1204b4707407f9b1604b46c34031811e00c40ae810f1e7101f66f08f6302663d2a03ccfe51c1a04d47ea4075a3c645ca018c075011d007e00f8fd31fca00c4707407789c2060a03acf6300623cea039c0b1021e04d47a44053807200b4051403b807226142eb8072805f00ec01f857f0aea14c40294003807200bc001802d0afe3e1418f4073801608842a2406f8afe01b2026c0150099001e00a8002800b0014003406d9d72001a034c069000d01ae4a4800680c70544003406181fa001a02ec087000d015e9af800680ab059c00340538646001a028c80b000d01369938006808f49bc0034045ab5e001a021d243000d00fe9918006807b46ec003403ba3be001a01cc649000d00de33280068067180c003402f8c02001a016c635000d00a633a8006804719cc00340218ce2001a008c669000d002e31b80068007002c0018f128017001c005939900063c3c0018010801749240039399013e0274460800700064bd40a3926d223e13841998f5f00163aa4b7f83010199007e00f8fd102ba383200fc10f02b6381a00ec7030006026200ac64b000d004e2fe8006801b3c9c75f85b71e45001e0448703000e073400195308013043c7eb4007800e06a405a801304b605c4a5a80b4800f02d400680090046040400381d7024a005474c801d00423acc8fc4015801a0404004805d03c6001c0eb81250076007401091f9007e5c9c05c400d83ae00240928237000e01040cc810100ba008c006819108ea072a006cebd012e3a62004c00d007a117c0048101024a001c02081d7033203bc01c863d1da6058c0f6880520de08ec07d8f9b136e3af2006c8f10345001e092801f000e00340eb8125016a007410d822300ba18f425d85132ed202fc256829120ce14ec0164007804202d4478805d06c600fc0118651024a0054017803b000e00a2017c1d711e211ec73f82491d3235c43974015816a0494184819106260494003400d816a003411b81250b2e00540c8803b28d6017408184031ccd005611b8125002a047c03c8e64802b00343be85970c9e04940808237002a00cc031802e8067117c833857f066a059408d807700d500560808036801b075c080804303ae040405a847d21be0026004812501b600540068013024a) (ReplayFast.packedGroup 2 0x180850001000e0108703006a002c01e8137001a000c00280550a8214c403480070012357a001c003001d00060128000801f007401f400d803a0102004d48d0001001e00e9488800b1c0c0184001800a000401680850085000600e8aa1003a0014003804b081200ec0004007803a001cabf800908d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37750 : (runProg 6 (evenMask 217) (s37750,get4 s37750 0) p37750).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6669 := (m.poolC false [51, 63] [12] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h39 h56 h60 h62 h64 h80 h84 h100 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have good : Claims4 f s37750 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3427,Z7710,(R u1 Z3 1)⟩,⟨Z605,Z4603,Z605,Z605⟩,⟨(R u60 Z1428 60),Z5242,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2275,Z6813,Z2275,Z2275⟩⟩,⟨⟨(R u65 Z130 65),Z3651,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z953,(R (R Z4818 u39 39) u103 103),Z953,Z953⟩,⟨(R u93 Z1591 93),Z5420,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2505 49),Z7086,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z306,(R Z4009 u100 100),Z306,Z306⟩,⟨Z1144,Z4960,Z1144,Z1144⟩,⟨Z1832,(R (R Z5590 u39 39) u103 103),Z1832,Z1832⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R Z7417 u16 16) u80 80),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z497,(R Z4277 u84 84),Z497,Z497⟩,⟨Z1342,Z5103,Z1342,Z1342⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u60 Z3054 60),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3495,Z7734,(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4740,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1469 29),(R (R Z5277 u39 39) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2324 109),Z6842,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3735,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z992,(R (R Z4851 u39 39) u103 103),Z992,Z992⟩,⟨Z1645,(R (R Z5446 u39 39) u103 103),Z1645,Z1645⟩,⟨(R u49 Z2525 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z351 u103 103),Z4066,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1181,Z4991,Z1181,Z1181⟩,⟨Z1936,(R (R Z5627 u39 39) u103 103),Z1936,Z1936⟩,⟨(R u62 Z2754 62),(R (R Z7434 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z528,Z4346,Z528,Z528⟩,⟨Z1360,(R (R Z5130 u39 39) u103 103),Z1360,Z1360⟩,⟨(R u106 Z2180 106),Z6406,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7522,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3538,(R Z7811 u64 64),(R u1 Z45 1)⟩,⟨Z767,Z4763,Z767,Z767⟩,⟨(R u93 Z1496 93),(R Z5331 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2382,(R (R Z6933 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z249,Z3826,Z249,Z249⟩,⟨(R u93 Z1070 93),Z4912,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5494,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z386,Z4104,Z386,Z386⟩,⟨Z1241,(R (R Z5030 u39 39) u103 103),Z1241,Z1241⟩,⟨Z1963,(R (R (R Z5709 u39 39) u100 100) u103 103),Z1963,Z1963⟩,⟨(R u56 Z2846 56),(R (R Z7450 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z550,(R Z4429 u100 100),Z550,Z550⟩,⟨Z1391,Z5178,Z1391,Z1391⟩,⟨Z2212,(R (R Z6733 u16 16) u80 80),Z2212,Z2212⟩,⟨Z3317,Z7618,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3616,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z894,(R (R Z4789 u84 84) u100 100),Z894,Z894⟩,⟨(R u93 Z1531 93),(R Z5364 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7054,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z287,Z3875,Z287,Z287⟩,⟨Z1124,(R Z4938 u84 84),Z1124,Z1124⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5534 u39 39) u103 103),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2613 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z455,Z4210,Z455,Z455⟩,⟨Z1304,(R Z5075 u84 84),Z1304,Z1304⟩,⟨Z2045,Z5974,Z2045,Z2045⟩,⟨(R u62 (R u60 Z2947 60) 62),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z574,(R (R Z4521 u39 39) u103 103),Z574,Z574⟩,⟨Z1412,Z5213,Z1412,Z1412⟩,⟨Z2239,(R (R Z6787 u16 16) u80 80),Z2239,Z2239⟩,⟨Z3359,(R Z7665 u24 24),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3451,Z7715,(R u1 Z11 1)⟩,⟨(R Z612 u80 80),(R (R Z4627 u39 39) u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u60 Z1432 60),(R (R Z5250 u39 39) u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2298 45),(R Z6820 u24 24),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z148,Z3671,Z148,Z148⟩,⟨Z959,Z4827,Z959,Z959⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5425,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2509 113),(R Z7112 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4018 u39 39) u103 103),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1148,Z4968,Z1148,Z1148⟩,⟨Z1836,Z5599,Z1836,Z1836⟩,⟨(R u113 Z2713 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4296 u84 84),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1346,(R (R Z5107 u39 39) u103 103),Z1346,Z1346⟩,⟨(R u106 Z2164 106),(R (R Z6318 u16 16) u80 80),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u60 Z3061 60),(R Z7489 u24 24),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,Z7743,(R u65 Z32 65)⟩,⟨(R Z695 u16 16),Z4745,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1475 29),(R (R Z5287 u39 39) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2331 45),Z6850,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3758,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z999,(R Z4863 u100 100),Z999,Z999⟩,⟨Z1654,(R (R Z5456 u39 39) u103 103),Z1654,Z1654⟩,⟨(R u49 Z2529 49),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z357,Z4078,Z357,Z357⟩,⟨Z1187,Z4997,Z1187,Z1187⟩,⟨Z1945,(R (R Z5655 u39 39) u103 103),Z1945,Z1945⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7438 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z532,Z4374,Z532,Z532⟩,⟨Z1370,Z5139,Z1370,Z1370⟩,⟨(R u106 Z2184 106),Z6534,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u127 Z3242 127),Z7533,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3566,Z7821,(R u65 Z65 65)⟩,⟨(R Z773 u80 80),Z4771,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1502 29),(R Z5341 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2409 109),(R (R Z6938 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z263,Z3830,Z263,Z263⟩,⟨(R u93 Z1083 93),(R Z4921 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1737 u42 42),Z5512,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2576 49),(R (R Z7303 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z395,(R Z4152 u100 100),Z395,Z395⟩,⟨(R Z1251 u120 120),Z5058,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1968,(R (R Z5726 u39 39) u103 103),Z1968,Z1968⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z7454 u16 16) u80 80),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z557,Z4446,Z557,Z557⟩,⟨Z1396,(R Z5196 u84 84),Z1396,Z1396⟩,⟨Z2218,(R (R Z6764 u16 16) u80 80),Z2218,Z2218⟩,⟨Z3325,(R Z7636 u24 24),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3620,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z908,Z4799,Z908,Z908⟩,⟨Z1553,(R (R Z5373 u84 84) u100 100),Z1553,Z1553⟩,⟨Z2469,(R (R Z7072 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨Z291,Z3879,Z291,Z291⟩,⟨Z1131,(R (R Z4942 u84 84) u100 100),Z1131,Z1131⟩,⟨Z1820,(R (R (R Z5543 u39 39) u100 100) u103 103),Z1820,Z1820⟩,⟨(R u113 Z2617 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z470,Z4219,Z470,Z470⟩,⟨Z1317,(R Z5079 u84 84),Z1317,Z1317⟩,⟨(R u56 Z2049 56),Z6002,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u62 Z2964 62),(R (R Z7471 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z581,Z4535,Z581,Z581⟩,⟨Z1416,Z5223,Z1416,Z1416⟩,⟨Z2247,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2247,Z2247⟩,⟨Z3378,(R Z7669 u24 24),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,Z7719,(R u65 Z20 65)⟩,⟨(R Z616 u80 80),(R (R Z4632 u39 39) u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1445,Z5259,Z1445,Z1445⟩,⟨(R u109 Z2313 109),(R (R Z6828 u24 24) u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z161,Z3689,Z161,Z161⟩,⟨Z980,Z4833,Z980,Z980⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5433 u100 100),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z332,Z4050,Z332,Z332⟩,⟨(R Z1171 u24 24),Z4973,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1844,(R Z5608 u100 100),Z1844,Z1844⟩,⟨(R u113 Z2726 113),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u106 Z505 106),Z4322,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1351,Z5116,Z1351,Z1351⟩,⟨(R u106 Z2171 106),(R (R Z6334 u16 16) u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u60 Z3068 60),(R Z7500 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3512,Z7769,(R u1 Z37 1)⟩,⟨(R Z720 u80 80),Z4753,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1485 93),(R Z5316 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2338 45),Z6858,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3762,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1009,(R (R Z4878 u39 39) u103 103),Z1009,Z1009⟩,⟨(R Z1658 u80 80),(R (R (R Z5465 u39 39) u100 100) u103 103),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2549 113),Z7245,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4084 u100 100),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1196,Z5006,Z1196,Z1196⟩,⟨Z1951,(R Z5666 u100 100),Z1951,Z1951⟩,⟨Z2787,(R (R Z7442 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z541,(R (R Z4390 u39 39) u103 103),Z541,Z541⟩,⟨Z1382,(R (R (R Z5149 u39 39) u100 100) u103 103),Z1382,Z1382⟩,⟨(R u106 Z2188 106),Z6574,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u127 Z3246 127),(R Z7556 u64 64),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3578,(R Z7845 u64 64),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4775,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1506 29),(R Z5346 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2421 109),(R (R Z6942 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z276,Z3860,Z276,Z276⟩,⟨Z1102,Z4925,Z1102,Z1102⟩,⟨Z1765,Z5521,Z1765,Z1765⟩,⟨(R u49 Z2588 49),Z7317,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4190 u84 84),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u29 Z1255 29),Z5062,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1972,(R (R (R Z5762 u39 39) u100 100) u103 103),Z1972,Z1972⟩,⟨(R u113 Z2921 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z562,Z4479,Z562,Z562⟩,⟨Z1403,(R (R (R Z5200 u39 39) u84 84) u103 103),Z1403,Z1403⟩,⟨Z2223,(R (R Z6779 u16 16) u80 80),Z2223,Z2223⟩,⟨Z3333,(R Z7645 u24 24),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3637,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z930 u84 84),(R Z4803 u100 100),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1564 29),(R (R (R Z5382 u39 39) u84 84) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2478,(R (R Z7076 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨Z295,Z3983,Z295,Z295⟩,⟨Z1135,(R Z4947 u84 84),Z1135,Z1135⟩,⟨Z1824,Z5553,Z1824,Z1824⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z7409 u16 16) u80 80),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R Z483 u42 42),Z4235,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1327,Z5088,Z1327,Z1327⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),(R Z6098 u64 64),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨Z2999,(R (R Z7475 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z590 u16 16),(R (R (R Z4558 u39 39) u100 100) u103 103),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 Z1420 60),(R (R Z5227 u39 39) u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2252 60),Z6799,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3395,(R (R Z7681 u24 24) u64 64),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3464,Z7723,(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4736,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5268 u100 100),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2318 109),(R Z6838 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z166,Z3719,Z166,Z166⟩,⟨(R Z985 u84 84),(R (R Z4841 u39 39) u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1637,Z5438,Z1637,Z1637⟩,⟨(R u113 Z2517 113),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z347,(R Z4058 u84 84),Z347,Z347⟩,⟨Z1177,Z4982,Z1177,Z1177⟩,⟨(R u109 Z1906 109),(R (R Z5617 u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z519,Z4334,Z519,Z519⟩,⟨Z1356,Z5121,Z1356,Z1356⟩,⟨(R u106 Z2176 106),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7511 u24 24) u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3528,Z7782,(R u1 Z41 1)⟩,⟨(R Z745 u16 16),Z4757,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1490 93),(R Z5322 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2359 109),Z6869,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3767,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1044 29),Z4907,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5475,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2553 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z380,(R (R Z4090 u39 39) u103 103),Z380,Z380⟩,⟨Z1200,(R Z5015 u100 100),Z1200,Z1200⟩,⟨Z1957,(R (R Z5681 u39 39) u103 103),Z1957,Z1957⟩,⟨(R u127 Z2831 127),(R (R Z7446 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z545,Z4422,Z545,Z545⟩,⟨Z1386,Z5159,Z1386,Z1386⟩,⟨Z2199,Z6630,Z2199,Z2199⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R Z7577 u24 24) u64 64),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z88,Z3594,Z88,Z88⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4785 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R (R Z5355 u39 39) u84 84) u103 103),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R Z2456 u64 64),(R Z6977 u24 24),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z283,Z3866,Z283,Z283⟩,⟨(R Z1118 u24 24),(R (R Z4929 u39 39) u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1791 u39 39),Z5526,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2603 113),Z7364,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4202,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1286 93),Z5067,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1976,(R (R Z5791 u39 39) u103 103),Z1976,Z1976⟩,⟨(R u113 Z2934 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z567,(R Z4513 u100 100),Z567,Z567⟩,⟨Z1408,Z5209,Z1408,Z1408⟩,⟨Z2235,(R (R Z6783 u16 16) u80 80),Z2235,Z2235⟩,⟨Z3341,(R Z7661 u24 24),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3644,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z934,Z4813,Z934,Z934⟩,⟨(R u93 Z1581 93),(R (R (R Z5392 u39 39) u84 84) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2486 u80 80),(R (R (R Z7081 u16 16) u64 64) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z299,Z4001,Z299,Z299⟩,⟨Z1140,Z4955,Z1140,Z1140⟩,⟨Z1828,Z5572,Z1828,Z1828⟩,⟨(R u60 Z2648 60),(R (R Z7413 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z491,(R Z4266 u84 84),Z491,Z491⟩,⟨Z1335,Z5093,Z1335,Z1335⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R Z6234 u16 16) u80 80),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R u127 Z3042 127),(R (R Z7479 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z595,(R (R Z4591 u39 39) u103 103),Z595,Z595⟩,⟨Z1424,(R Z5237 u100 100),Z1424,Z1424⟩,⟨(R u60 Z2262 60),(R Z6806 u24 24),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3415,Z7705,Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3428,(R Z7711 u64 64),(R u1 Z5 1)⟩,⟨Z606,Z4604,Z606,Z606⟩,⟨(R u60 Z1429 60),Z5247,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u106 Z2281 106),(R Z6817 u64 64),(R u106 Z2281 106),(R u106 Z2281 106)⟩⟩,⟨⟨Z141,Z3656,Z141,Z141⟩,⟨Z954,Z4820,Z954,Z954⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5421 u100 100),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2506 113),Z7089,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z308,Z4014,Z308,Z308⟩,⟨Z1145,Z4961,Z1145,Z1145⟩,⟨Z1833,Z5592,Z1833,Z1833⟩,⟨(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R (R Z7418 u16 16) u80 80),(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4278 u84 84),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1343,Z5104,Z1343,Z1343⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z6306 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u60 Z3055 60),(R (R Z7486 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3496,Z7735,(R u65 Z29 65)⟩,⟨Z671,(R Z4741 u100 100),Z671,Z671⟩,⟨(R u29 Z1470 29),Z5279,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2326 109),Z6843,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z189 u100 100),Z3739,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z993,Z4854,Z993,Z993⟩,⟨Z1647,Z5449,Z1647,Z1647⟩,⟨(R u49 Z2526 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4070,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1183,(R Z4992 u100 100),Z1183,Z1183⟩,⟨Z1937,Z5638,Z1937,Z1937⟩,⟨Z2770,(R (R Z7435 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z529,Z4347,Z529,Z529⟩,⟨Z1362,Z5132,Z1362,Z1362⟩,⟨(R u106 Z2181 106),Z6426,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7524,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3540,(R Z7816 u64 64),(R u65 Z62 65)⟩,⟨Z768,(R Z4768 u84 84),Z768,Z768⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z5332 u39 39) u84 84) u103 103),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2383 45),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z258,Z3827,Z258,Z258⟩,⟨(R u93 Z1076 93),(R (R Z4913 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1712,Z5509,Z1712,Z1712⟩,⟨(R u113 Z2558 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z389,(R Z4126 u84 84),Z389,Z389⟩,⟨(R Z1248 u84 84),(R (R Z5031 u39 39) u103 103),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1964,(R Z5711 u100 100),Z1964,Z1964⟩,⟨(R u56 Z2852 56),(R (R Z7451 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z551,Z4435,Z551,Z551⟩,⟨Z1393,(R Z5193 u84 84),Z1393,Z1393⟩,⟨Z2213,(R (R Z6749 u16 16) u80 80),Z2213,Z2213⟩,⟨Z3318,(R Z7622 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3617,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z900,(R Z4790 u84 84),Z900,Z900⟩,⟨(R u93 Z1532 93),(R (R (R Z5365 u39 39) u84 84) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7068 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z288,Z3876,Z288,Z288⟩,⟨Z1125,(R Z4939 u84 84),Z1125,Z1125⟩,⟨(R Z1815 u100 100),Z5536,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2614 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z459,Z4211,Z459,Z459⟩,⟨Z1307,(R Z5076 u84 84),Z1307,Z1307⟩,⟨(R u56 Z2046 56),Z5978,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u62 Z2953 62),(R (R Z7468 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z575,(R (R Z4522 u39 39) u103 103),Z575,Z575⟩,⟨Z1413,(R (R Z5214 u39 39) u103 103),Z1413,Z1413⟩,⟨Z2240,(R (R Z6788 u16 16) u80 80),Z2240,Z2240⟩,⟨Z3372,(R (R Z7666 u24 24) u64 64),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3452,Z7716,(R u1 Z12 1)⟩,⟨(R Z613 u80 80),(R (R Z4629 u39 39) u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u60 Z1433 60),Z5252,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2301 45),(R Z6821 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z158,Z3672,Z158,Z158⟩,⟨Z960,(R Z4828 u100 100),Z960,Z960⟩,⟨Z1606,Z5426,Z1606,Z1606⟩,⟨(R u113 Z2510 113),(R Z7113 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z328,(R (R Z4019 u39 39) u103 103),Z328,Z328⟩,⟨Z1167,(R Z4969 u100 100),Z1167,Z1167⟩,⟨Z1837,(R (R Z5600 u39 39) u103 103),Z1837,Z1837⟩,⟨(R u113 Z2714 113),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z502,Z4313,Z502,Z502⟩,⟨Z1347,Z5109,Z1347,Z1347⟩,⟨(R u106 Z2165 106),(R (R Z6322 u16 16) u80 80),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u60 Z3062 60),Z7490,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,Z7748,(R u65 Z34 65)⟩,⟨Z714,Z4746,Z714,Z714⟩,⟨(R u29 Z1477 29),Z5298,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6855 u64 64),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3759,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1003,(R (R Z4868 u39 39) u103 103),Z1003,Z1003⟩,⟨(R Z1655 u80 80),Z5458,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2530 49),Z7240,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z360,(R Z4081 u100 100),Z360,Z360⟩,⟨Z1190,(R Z5002 u100 100),Z1190,Z1190⟩,⟨Z1946,Z5658,Z1946,Z1946⟩,⟨(R Z2783 u120 120),(R (R Z7439 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z534,Z4378,Z534,Z534⟩,⟨Z1374,(R (R Z5140 u39 39) u103 103),Z1374,Z1374⟩,⟨(R u106 Z2185 106),Z6538,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u127 Z3243 127),Z7546,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3572,Z7830,(R u65 Z66 65)⟩,⟨(R Z774 u80 80),Z4772,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1503 29),(R (R Z5342 u84 84) u100 100),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z6939 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z267,Z3854,Z267,Z267⟩,⟨Z1091,Z4922,Z1091,Z1091⟩,⟨(R u106 Z1755 106),(R (R Z5513 u39 39) u103 103),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2578 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z398,(R (R Z4158 u39 39) u103 103),Z398,Z398⟩,⟨(R (R Z1252 u84 84) u120 120),Z5059,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z1969,(R (R Z5727 u39 39) u103 103),Z1969,Z1969⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7455 u16 16) u80 80),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z559,Z4452,Z559,Z559⟩,⟨Z1400,(R Z5197 u84 84),Z1400,Z1400⟩,⟨Z2219,Z6771,Z2219,Z2219⟩,⟨Z3327,(R Z7637 u24 24),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3632,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z926,Z4800,Z926,Z926⟩,⟨(R u29 Z1554 29),(R (R (R (R Z5374 u39 39) u84 84) u100 100) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2472,(R (R Z7073 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z292,Z3881,Z292,Z292⟩,⟨Z1132,(R Z4943 u84 84),Z1132,Z1132⟩,⟨Z1821,(R Z5545 u100 100),Z1821,Z1821⟩,⟨Z2628,(R (R Z7406 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z471,(R (R Z4222 u39 39) u103 103),Z471,Z471⟩,⟨Z1321,(R (R (R Z5080 u39 39) u84 84) u103 103),Z1321,Z1321⟩,⟨(R u56 Z2050 56),Z6006,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u106 Z2982 106),(R (R Z7472 u16 16) u80 80),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z585,Z4536,Z585,Z585⟩,⟨(R u60 Z1417 60),Z5224,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2248 60),Z6793,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3385,(R (R Z7672 u24 24) u64 64),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,Z7720,(R u65 Z21 65)⟩,⟨(R Z617 u80 80),Z4733,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1451,(R (R Z5260 u39 39) u103 103),Z1451,Z1451⟩,⟨(R u109 Z2314 109),Z6831,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z163,Z3691,Z163,Z163⟩,⟨Z981,Z4838,Z981,Z981⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5434,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2514 113),Z7180,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z334,Z4051,Z334,Z334⟩,⟨(R Z1172 u24 24),Z4974,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1871,(R (R (R Z5609 u39 39) u100 100) u103 103),Z1871,Z1871⟩,⟨(R Z2731 u125 125),(R (R (R Z7427 u16 16) u24 24) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z506,Z4325,Z506,Z506⟩,⟨Z1353,(R Z5117 u100 100),Z1353,Z1353⟩,⟨(R u106 Z2173 106),(R (R Z6338 u16 16) u80 80),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u60 Z3072 60),(R Z7501 u24 24),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3517,Z7770,(R u1 Z38 1)⟩,⟨(R Z721 u80 80),Z4754,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1486 93),(R (R Z5317 u84 84) u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6863,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u65 Z226 65),Z3763,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1014 u24 24),Z4904,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5467 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2550 113),Z7246,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4086,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1197,Z5007,Z1197,Z1197⟩,⟨Z1953,(R Z5667 u100 100),Z1953,Z1953⟩,⟨(R u56 Z2791 56),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z542,Z4397,Z542,Z542⟩,⟨Z1383,(R Z5151 u100 100),Z1383,Z1383⟩,⟨Z2189,Z6578,Z2189,Z2189⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7567 u24 24),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3579,(R Z7847 u64 64),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4776 u39 39) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5347 u84 84),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z6943 u16 16) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z277,Z3861,Z277,Z277⟩,⟨Z1114,Z4926,Z1114,Z1114⟩,⟨(R Z1787 u39 39),(R Z5522 u100 100),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2590 49),Z7318,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z404 u80 80),Z4194,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u29 Z1266 29),(R Z5063 u100 100),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1973,(R (R (R Z5763 u39 39) u100 100) u103 103),Z1973,Z1973⟩,⟨(R u113 Z2927 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z563,(R (R Z4481 u39 39) u103 103),Z563,Z563⟩,⟨Z1404,(R Z5202 u84 84),Z1404,Z1404⟩,⟨Z2224,(R (R Z6780 u16 16) u80 80),Z2224,Z2224⟩,⟨Z3335,(R Z7646 u24 24),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z931 u84 84),Z4804,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1565 29),(R Z5384 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2483 u80 80),(R (R Z7077 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z296,(R Z3986 u84 84),Z296,Z296⟩,⟨Z1136,Z4952,Z1136,Z1136⟩,⟨Z1825,Z5554,Z1825,Z1825⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z486,(R Z4254 u84 84),Z486,Z486⟩,⟨Z1328,Z5089,Z1328,Z1328⟩,⟨(R (R Z2078 u100 100) u103 103),(R (R Z6110 u16 16) u80 80),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u60 Z3009 60),(R (R Z7476 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R Z4559 u39 39) u100 100) u103 103),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1421,Z5229,Z1421,Z1421⟩,⟨(R u60 Z2259 60),Z6800,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3399,(R (R Z7686 u24 24) u64 64),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,(R Z7726 u64 64),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4737,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R (R Z5269 u39 39) u100 100) u103 103),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2319 109),Z6839,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z167,Z3721,Z167,Z167⟩,⟨(R Z986 u84 84),Z4844,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1639,Z5443,Z1639,Z1639⟩,⟨(R u113 Z2518 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4062,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1178,(R (R Z4983 u39 39) u103 103),Z1178,Z1178⟩,⟨(R u109 Z1917 109),Z5619,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u62 (R u56 Z2748 56) 62),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z522,(R (R Z4337 u39 39) u103 103),Z522,Z522⟩,⟨Z1357,Z5122,Z1357,Z1357⟩,⟨(R u106 Z2177 106),Z6350,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7516,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3531,Z7797,(R u1 Z42 1)⟩,⟨(R Z746 u16 16),(R Z4758 u100 100),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1491 93),(R Z5328 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6873 u64 64),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3773,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1050 29),Z4908,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5476,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z382,(R (R Z4091 u39 39) u103 103),Z382,Z382⟩,⟨Z1229,(R (R Z5021 u39 39) u103 103),Z1229,Z1229⟩,⟨Z1960,(R (R Z5682 u39 39) u103 103),Z1960,Z1960⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7447 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z546,Z4423,Z546,Z546⟩,⟨Z1388,Z5160,Z1388,Z1388⟩,⟨Z2209,(R Z6669 u64 64),Z2209,Z2209⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7582,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4786 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1527 93),(R Z5357 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2457 u16 16),(R (R Z6981 u24 24) u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z284,Z3868,Z284,Z284⟩,⟨(R Z1119 u24 24),Z4931,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1811,Z5527,Z1811,Z1811⟩,⟨(R u113 Z2604 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4203,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1287 93),Z5068,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2030,Z5802,Z2030,Z2030⟩,⟨(R u113 Z2939 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z568,Z4517,Z568,Z568⟩,⟨Z1409,Z5210,Z1409,Z1409⟩,⟨Z2236,(R (R Z6784 u16 16) u80 80),Z2236,Z2236⟩,⟨Z3351,(R Z7662 u24 24),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3645,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z936,Z4814,Z936,Z936⟩,⟨(R u93 Z1582 93),(R Z5403 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2487 u80 80),Z7082,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z300,Z4002,Z300,Z300⟩,⟨Z1141,(R Z4956 u100 100),Z1141,Z1141⟩,⟨Z1829,Z5587,Z1829,Z1829⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R Z7414 u16 16) u80 80),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4270 u84 84),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1336,(R (R Z5094 u39 39) u103 103),Z1336,Z1336⟩,⟨(R (R Z2082 u100 100) u120 120),(R (R Z6294 u16 16) u80 80),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u127 Z3043 127),(R (R Z7481 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z599,Z4597,Z599,Z599⟩,⟨Z1425,Z5238,Z1425,Z1425⟩,⟨(R Z2264 u42 42),Z6807,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3417,Z7706,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3432,Z7712,(R u1 Z8 1)⟩,⟨Z607,(R (R Z4625 u39 39) u103 103),Z607,Z607⟩,⟨Z1430,(R Z5248 u100 100),Z1430,Z1430⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z6818 u24 24),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩⟩,⟨⟨Z146,Z3660,Z146,Z146⟩,⟨Z955,Z4821,Z955,Z955⟩,⟨(R u93 Z1593 93),Z5422,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2507 113),(R Z7108 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z314,Z4015,Z314,Z314⟩,⟨Z1146,Z4966,Z1146,Z1146⟩,⟨Z1834,Z5593,Z1834,Z1834⟩,⟨(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R (R Z7419 u16 16) u80 80),(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z499,(R (R (R Z4282 u39 39) u84 84) u103 103),Z499,Z499⟩,⟨Z1344,(R Z5105 u100 100),Z1344,Z1344⟩,⟨(R u109 Z2121 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3056 60),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,Z7741,(R u65 Z30 65)⟩,⟨(R Z693 u16 16),Z4742,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1473 29),Z5280,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6848,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3741,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z997,(R Z4859 u100 100),Z997,Z997⟩,⟨Z1650,(R Z5454 u100 100),Z1650,Z1650⟩,⟨(R u49 Z2527 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z353,Z4071,Z353,Z353⟩,⟨Z1184,Z4993,Z1184,Z1184⟩,⟨Z1940,(R Z5653 u100 100),Z1940,Z1940⟩,⟨Z2779,(R (R Z7436 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z530,Z4351,Z530,Z530⟩,⟨Z1368,Z5133,Z1368,Z1368⟩,⟨(R u106 Z2182 106),Z6502,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7525,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3559,Z7818,(R u65 Z63 65)⟩,⟨(R Z771 u80 80),Z4769,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1500,(R Z5334 u84 84),Z1500,Z1500⟩,⟨(R u45 Z2386 45),(R (R Z6935 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z261,Z3828,Z261,Z261⟩,⟨(R u93 Z1077 93),Z4915,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1735,Z5510,Z1735,Z1735⟩,⟨Z2574,(R (R Z7300 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z391,Z4134,Z391,Z391⟩,⟨(R (R Z1249 u84 84) u120 120),Z5042,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1966,(R (R Z5717 u39 39) u103 103),Z1966,Z1966⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z555,(R (R Z4437 u39 39) u103 103),Z555,Z555⟩,⟨Z1394,(R Z5194 u84 84),Z1394,Z1394⟩,⟨Z2214,Z6756,Z2214,Z2214⟩,⟨Z3321,(R Z7626 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3618,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z906,(R (R (R Z4791 u39 39) u84 84) u103 103),Z906,Z906⟩,⟨(R u93 Z1534 93),(R Z5367 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2466,(R (R (R Z7070 u16 16) u24 24) u80 80),Z2466,Z2466⟩⟩,⟨⟨Z289,Z3877,Z289,Z289⟩,⟨Z1127,(R Z4940 u84 84),Z1127,Z1127⟩,⟨(R Z1817 u103 103),Z5537,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2615 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z460,Z4217,Z460,Z460⟩,⟨Z1315,(R Z5077 u84 84),Z1315,Z1315⟩,⟨(R u56 Z2047 56),Z5986,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 (R u60 Z2957 60) 62),(R (R Z7469 u16 16) u80 80),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z579,(R (R Z4523 u39 39) u103 103),Z579,Z579⟩,⟨Z1414,Z5216,Z1414,Z1414⟩,⟨Z2241,(R (R Z6789 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3373,(R Z7667 u24 24),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3455,(R Z7717 u64 64),(R u1 Z18 1)⟩,⟨(R Z614 u80 80),(R (R Z4630 u39 39) u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1440,Z5253,Z1440,Z1440⟩,⟨(R u45 Z2303 45),(R Z6822 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z159,Z3675,Z159,Z159⟩,⟨Z962,Z4829,Z962,Z962⟩,⟨(R (R Z1627 u16 16) u24 24),Z5431,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2511 113),(R (R Z7117 u24 24) u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z329,Z4031,Z329,Z329⟩,⟨(R Z1169 u24 24),Z4970,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1838,Z5602,Z1838,Z1838⟩,⟨(R u113 Z2719 113),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u106 Z503 106),Z4314,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1348,Z5110,Z1348,Z1348⟩,⟨(R u106 Z2166 106),(R (R Z6326 u16 16) u80 80),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u60 Z3066 60),Z7494,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨Z35,Z3506,Z7749,Z35⟩,⟨(R Z718 u80 80),Z4751,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5313 u84 84),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2333 45),Z6856,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3760,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1004,Z4871,Z1004,Z1004⟩,⟨(R Z1656 u80 80),Z5459,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2531 49),Z7242,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z366,(R Z4082 u100 100),Z366,Z366⟩,⟨Z1193,Z5003,Z1193,Z1193⟩,⟨Z1948,(R Z5663 u100 100),Z1948,Z1948⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7440 u16 16) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z536,Z4385,Z536,Z536⟩,⟨Z1380,Z5142,Z1380,Z1380⟩,⟨(R u106 Z2186 106),Z6546,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u127 Z3244 127),(R Z7551 u64 64),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3574,(R Z7836 u64 64),(R u65 Z67 65)⟩,⟨Z776,Z4773,Z776,Z776⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5343 u84 84),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2412 109),(R (R Z6940 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z270,Z3858,Z270,Z270⟩,⟨Z1095,Z4923,Z1095,Z1095⟩,⟨(R u106 Z1756 106),Z5515,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2579 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4159 u39 39) u103 103),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R (R Z1253 u84 84) u120 120),Z5060,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z1970,(R (R (R Z5753 u39 39) u100 100) u103 103),Z1970,Z1970⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z7457 u16 16) u80 80),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z560,Z4470,Z560,Z560⟩,⟨Z1401,(R (R Z5198 u84 84) u100 100),Z1401,Z1401⟩,⟨Z2220,Z6773,Z2220,Z2220⟩,⟨Z3328,(R Z7640 u24 24),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3633,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z927,Z4801,Z927,Z927⟩,⟨(R u29 Z1555 29),(R (R Z5376 u84 84) u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2473,(R (R Z7074 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨Z293,Z3974,Z293,Z293⟩,⟨Z1133,(R (R (R Z4944 u39 39) u84 84) u103 103),Z1133,Z1133⟩,⟨Z1822,(R Z5546 u100 100),Z1822,Z1822⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7407 u16 16) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z476,(R (R Z4223 u39 39) u103 103),Z476,Z476⟩,⟨Z1322,(R Z5082 u84 84),Z1322,Z1322⟩,⟨(R Z2052 u39 39),(R Z6026 u64 64),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u106 Z2992 106),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4553 u100 100),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1418,(R Z5225 u100 100),Z1418,Z1418⟩,⟨Z2249,(R Z6794 u24 24),Z2249,Z2249⟩,⟨Z3393,(R (R Z7677 u24 24) u64 64),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3462,Z7721,(R u65 Z22 65)⟩,⟨Z618,Z4734,Z618,Z618⟩,⟨(R (R Z1461 u84 84) u124 124),Z5262,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2315 109),Z6833,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z164,Z3716,Z164,Z164⟩,⟨(R Z983 u84 84),(R Z4839 u100 100),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5435 u39 39) u103 103),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2515 113),(R Z7187 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z340,Z4054,Z340,Z340⟩,⟨(R Z1173 u24 24),Z4980,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1894 u39 39),(R Z5611 u100 100),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2734,(R (R (R Z7428 u16 16) u24 24) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z512,Z4326,Z512,Z512⟩,⟨Z1354,Z5118,Z1354,Z1354⟩,⟨(R u106 Z2174 106),(R (R Z6341 u16 16) u80 80),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7506 u24 24),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,Z7771,(R u1 Z39 1)⟩,⟨Z722,Z4755,Z722,Z722⟩,⟨(R u93 Z1487 93),(R Z5318 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6864,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3764,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1015 u24 24),(R Z4905 u84 84),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5468 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2551 113),(R Z7247 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4087,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1198,(R Z5012 u100 100),Z1198,Z1198⟩,⟨Z1954,(R (R Z5672 u39 39) u103 103),Z1954,Z1954⟩,⟨(R u56 Z2794 56),(R (R Z7444 u16 16) u80 80),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z543,Z4402,Z543,Z543⟩,⟨Z1384,(R Z5152 u100 100),Z1384,Z1384⟩,⟨Z2197,Z6602,Z2197,Z2197⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7570 u24 24),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4779,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1508 29),(R Z5352 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2435,(R (R Z6944 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z281,Z3863,Z281,Z281⟩,⟨(R Z1116 u24 24),(R Z4927 u100 100),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1788 u39 39),Z5523,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2591 49),Z7345,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z405 u80 80),Z4195,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1278,Z5064,Z1278,Z1278⟩,⟨Z1974,(R Z5774 u100 100),Z1974,Z1974⟩,⟨(R u113 Z2928 113),(R (R Z7461 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z564,(R (R Z4483 u39 39) u103 103),Z564,Z564⟩,⟨Z1406,(R Z5203 u84 84),Z1406,Z1406⟩,⟨Z2225,(R (R (R Z6781 u16 16) u24 24) u80 80),Z2225,Z2225⟩,⟨Z3337,(R Z7653 u24 24),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z932 u84 84),(R (R Z4805 u39 39) u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1567 29),(R Z5385 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2484 u80 80),(R (R Z7078 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z297,Z3989,Z297,Z297⟩,⟨Z1137,Z4953,Z1137,Z1137⟩,⟨Z1826,(R (R Z5560 u39 39) u103 103),Z1826,Z1826⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z488,(R Z4258 u84 84),Z488,Z488⟩,⟨Z1329,Z5090,Z1329,Z1329⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),(R Z6166 u64 64),(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨(R u127 Z3037 127),(R (R Z7477 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z593,(R (R (R Z4560 u39 39) u100 100) u103 103),Z593,Z593⟩,⟨(R u60 Z1422 60),Z5230,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2260,Z6801,Z2260,Z2260⟩,⟨Z3412,(R Z7696 u64 64),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,Z7730,(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4738,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5271 u100 100),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2321 109),Z6840,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z172,Z3726,Z172,Z172⟩,⟨Z988,(R Z4849 u100 100),Z988,Z988⟩,⟨Z1641,(R Z5444 u100 100),Z1641,Z1641⟩,⟨(R u113 Z2519 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4063,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1179,Z4985,Z1179,Z1179⟩,⟨(R Z1920 u103 103),Z5620,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z524,(R (R Z4338 u39 39) u103 103),Z524,Z524⟩,⟨Z1358,Z5127,Z1358,Z1358⟩,⟨(R u106 Z2178 106),Z6358,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7517,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3534,Z7801,(R u1 Z43 1)⟩,⟨(R Z747 u16 16),Z4759,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1493 93),(R Z5329 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z6886 u16 16) u80 80),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨Z244,Z3774,Z244,Z244⟩,⟨(R u29 Z1057 29),Z4909,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5482 u39 39) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2555 113),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z383,Z4099,Z383,Z383⟩,⟨Z1230,Z5023,Z1230,Z1230⟩,⟨Z1961,Z5693,Z1961,Z1961⟩,⟨(R u56 Z2841 56),(R (R Z7448 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z547,Z4425,Z547,Z547⟩,⟨Z1389,(R (R Z5166 u39 39) u103 103),Z1389,Z1389⟩,⟨Z2210,(R Z6670 u64 64),Z2210,Z2210⟩,⟨(R u127 Z3300 127),Z7583,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3614,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4787 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1528 93),(R Z5358 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7038 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z285,Z3873,Z285,Z285⟩,⟨(R Z1121 u24 24),Z4932,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5532 u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2605 113),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4206,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1292 93),(R Z5073 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2042 56),(R (R Z5823 u39 39) u103 103),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z2942 u125 125),(R (R Z7465 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z569,Z4518,Z569,Z569⟩,⟨Z1410,Z5211,Z1410,Z1410⟩,⟨Z2237,(R (R Z6785 u16 16) u80 80),Z2237,Z2237⟩,⟨Z3352,(R Z7663 u24 24),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3647,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z941,Z4815,Z941,Z941⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5418,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2490 49),(R Z7083 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z302,Z4005,Z302,Z302⟩,⟨Z1142,Z4957,Z1142,Z1142⟩,⟨Z1830,(R Z5588 u100 100),Z1830,Z1830⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z7415 u16 16) u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4274 u84 84) u100 100),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1337,Z5096,Z1337,Z1337⟩,⟨Z2083,(R (R Z6298 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u127 Z3044 127),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z600,Z4599,Z600,Z600⟩,⟨(R u60 Z1426 60),(R (R Z5239 u39 39) u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u106 Z2269 106),Z6811,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3422,Z7707,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3434,Z7713,(R u1 Z10 1)⟩,⟨Z611,(R (R Z4626 u39 39) u103 103),Z611,Z611⟩,⟨(R u60 Z1431 60),Z5249,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2297 45),(R Z6819 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z147,Z3665,Z147,Z147⟩,⟨Z958,Z4826,Z958,Z958⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5423 u39 39) u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2508 113),(R Z7111 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z317,(R (R Z4017 u39 39) u103 103),Z317,Z317⟩,⟨Z1147,Z4967,Z1147,Z1147⟩,⟨Z1835,(R Z5598 u100 100),Z1835,Z1835⟩,⟨(R u113 Z2708 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4294 u84 84),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1345,Z5106,Z1345,Z1345⟩,⟨(R u109 Z2122 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3060 60),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,Z7742,(R u65 Z31 65)⟩,⟨(R Z694 u16 16),(R (R Z4743 u39 39) u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1474 29),(R (R Z5286 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2329,Z6849,Z2329,Z2329⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3756,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z998,(R (R (R Z4860 u39 39) u100 100) u103 103),Z998,Z998⟩,⟨(R Z1653 u80 80),Z5455,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2528 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z354,Z4074,Z354,Z354⟩,⟨Z1186,(R (R Z4994 u39 39) u103 103),Z1186,Z1186⟩,⟨Z1943,Z5654,Z1943,Z1943⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7437 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z531,Z4370,Z531,Z531⟩,⟨Z1369,(R Z5138 u100 100),Z1369,Z1369⟩,⟨(R u106 Z2183 106),Z6510,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7532,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3564,Z7820,(R u65 Z64 65)⟩,⟨(R Z772 u80 80),Z4770,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1501 29),(R Z5335 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),(R (R Z6936 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z262,Z3829,Z262,Z262⟩,⟨(R u93 Z1082 93),Z4916,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1736 u42 42),(R Z5511 u100 100),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2575,(R (R Z7301 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z392,Z4146,Z392,Z392⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z5057 u84 84),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z1967,Z5719,Z1967,Z1967⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7453 u16 16) u80 80),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z556,(R (R Z4438 u39 39) u103 103),Z556,Z556⟩,⟨Z1395,(R Z5195 u84 84),Z1395,Z1395⟩,⟨Z2217,(R Z6763 u64 64),Z2217,Z2217⟩,⟨Z3323,(R Z7635 u24 24),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3619,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z907,(R Z4794 u84 84),Z907,Z907⟩,⟨(R Z1552 u126 126),(R Z5368 u84 84),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2467,(R (R Z7071 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨Z290,Z3878,Z290,Z290⟩,⟨Z1128,(R Z4941 u84 84),Z1128,Z1128⟩,⟨Z1819,(R Z5542 u100 100),Z1819,Z1819⟩,⟨(R u113 Z2616 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z465,Z4218,Z465,Z465⟩,⟨Z1316,(R (R Z5078 u84 84) u100 100),Z1316,Z1316⟩,⟨Z2048,Z5994,Z2048,Z2048⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R Z7470 u16 16) u80 80),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z580,Z4531,Z580,Z580⟩,⟨Z1415,Z5217,Z1415,Z1415⟩,⟨Z2242,(R (R Z6791 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3375,(R Z7668 u24 24),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3456,Z7718,(R u65 Z19 65)⟩,⟨Z615,(R (R Z4631 u39 39) u103 103),Z615,Z615⟩,⟨Z1442,(R Z5258 u100 100),Z1442,Z1442⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6823 u24 24),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z160,Z3677,Z160,Z160⟩,⟨Z979,(R (R Z4830 u39 39) u103 103),Z979,Z979⟩,⟨(R (R Z1628 u24 24) u64 64),Z5432,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2512 113),(R Z7166 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z331,Z4032,Z331,Z331⟩,⟨(R Z1170 u24 24),(R (R Z4971 u39 39) u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1839,Z5603,Z1839,Z1839⟩,⟨(R u113 Z2720 113),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u106 Z504 106),Z4318,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1349,Z5115,Z1349,Z1349⟩,⟨(R u106 Z2170 106),(R (R Z6330 u16 16) u80 80),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u60 Z3067 60),Z7495,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3510,Z7754,(R u1 Z36 1)⟩,⟨(R Z719 u80 80),(R Z4752 u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1484 93),(R Z5315 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6857,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u1 Z200 1),Z3761,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1005,(R (R Z4877 u39 39) u103 103),Z1005,Z1005⟩,⟨(R Z1657 u80 80),(R Z5464 u100 100),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2532 49),Z7244,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4083 u100 100),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1195,(R (R Z5004 u39 39) u103 103),Z1195,Z1195⟩,⟨Z1949,(R (R (R Z5664 u39 39) u100 100) u103 103),Z1949,Z1949⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7441 u16 16) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z539,Z4386,Z539,Z539⟩,⟨Z1381,(R Z5148 u100 100),Z1381,Z1381⟩,⟨(R u106 Z2187 106),Z6570,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3245 127),Z7552,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,Z7840,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4774 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1505 29),(R (R (R Z5344 u39 39) u84 84) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z6941 u16 16) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z275,Z3859,Z275,Z275⟩,⟨Z1101,Z4924,Z1101,Z1101⟩,⟨(R Z1761 u100 100),Z5516,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2587 49),Z7309,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4160 u39 39) u103 103),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1254,Z5061,Z1254,Z1254⟩,⟨Z1971,(R Z5755 u100 100),Z1971,Z1971⟩,⟨(R u49 Z2913 49),(R (R Z7458 u16 16) u80 80),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z561,Z4478,Z561,Z561⟩,⟨Z1402,(R Z5199 u84 84),Z1402,Z1402⟩,⟨Z2222,(R Z6778 u64 64),Z2222,Z2222⟩,⟨Z3331,(R (R Z7642 u24 24) u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z929,Z4802,Z929,Z929⟩,⟨(R u29 Z1556 29),(R (R Z5377 u84 84) u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2475,(R (R Z7075 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z294,Z3982,Z294,Z294⟩,⟨Z1134,(R Z4946 u84 84),Z1134,Z1134⟩,⟨Z1823,(R (R Z5551 u39 39) u103 103),Z1823,Z1823⟩,⟨(R u60 Z2637 60),(R (R Z7408 u16 16) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R Z481 u42 42),Z4231,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1323,(R Z5083 u84 84),Z1323,Z1323⟩,⟨Z2071,(R (R Z6042 u16 16) u80 80),Z2071,Z2071⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7474 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z588 u16 16),(R (R (R Z4557 u39 39) u100 100) u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1419,Z5226,Z1419,Z1419⟩,⟨(R u60 Z2250 60),Z6795,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3394,(R Z7679 u24 24),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3463,(R Z7722 u64 64),(R u65 Z23 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4735 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1462 u124 124),Z5263,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2317 109),Z6834,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z165,Z3718,Z165,Z165⟩,⟨(R Z984 u84 84),Z4840,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5437,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2516 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z343,Z4055,Z343,Z343⟩,⟨Z1175,(R Z4981 u100 100),Z1175,Z1175⟩,⟨(R u109 Z1905 109),(R Z5612 u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z518,Z4327,Z518,Z518⟩,⟨Z1355,(R (R Z5119 u39 39) u103 103),Z1355,Z1355⟩,⟨(R u106 Z2175 106),(R (R Z6342 u16 16) u80 80),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7507 u24 24),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3524,Z7776,(R u1 Z40 1)⟩,⟨Z724,Z4756,Z724,Z724⟩,⟨(R u93 Z1489 93),(R (R (R Z5319 u39 39) u84 84) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),(R Z6868 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3765,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1042,Z4906,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5473 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2552 113),(R Z7286 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4089 u39 39) u103 103),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1199,(R (R (R Z5013 u39 39) u100 100) u103 103),Z1199,Z1199⟩,⟨Z1956,Z5674,Z1956,Z1956⟩,⟨(R u127 Z2828 127),(R (R Z7445 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z544,Z4404,Z544,Z544⟩,⟨Z1385,(R (R Z5157 u39 39) u103 103),Z1385,Z1385⟩,⟨Z2198,Z6606,Z2198,Z2198⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7572 u24 24),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z87,Z3591,Z87,Z87⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4784 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5353 u84 84) u100 100),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2446,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2446,Z2446⟩⟩,⟨⟨Z282,Z3864,Z282,Z282⟩,⟨(R Z1117 u24 24),Z4928,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1789,(R (R Z5524 u39 39) u103 103),Z1789,Z1789⟩,⟨(R u113 Z2602 113),(R Z7352 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4201,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1281 93),(R (R Z5065 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,(R (R Z5790 u39 39) u103 103),Z1975,Z1975⟩,⟨(R u113 Z2933 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z565,Z4496,Z565,Z565⟩,⟨Z1407,Z5208,Z1407,Z1407⟩,⟨Z2231,(R (R Z6782 u16 16) u80 80),Z2231,Z2231⟩,⟨Z3339,(R Z7654 u24 24),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3642,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z933 u84 84),Z4808,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1580 93),(R (R (R Z5391 u39 39) u84 84) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2485 u80 80),(R (R Z7080 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z298,Z3991,Z298,Z298⟩,⟨Z1139,Z4954,Z1139,Z1139⟩,⟨Z1827,(R (R Z5561 u39 39) u103 103),Z1827,Z1827⟩,⟨(R u56 Z2647 56),(R (R Z7412 u16 16) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4262 u84 84),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1330,Z5091,Z1330,Z1330⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z6174 u16 16) u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u127 Z3038 127),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z594,(R (R Z4589 u39 39) u103 103),Z594,Z594⟩,⟨(R u60 Z1423 60),Z5236,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2261 60),(R Z6805 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3413,(R Z7704 u64 64),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3489,Z7733,(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4739,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1468 29),(R Z5272 u100 100),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),Z6841,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z178,Z3733,Z178,Z178⟩,⟨Z991,Z4850,Z991,Z991⟩,⟨Z1643,Z5445,Z1643,Z1643⟩,⟨(R u113 Z2521 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4065,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1180,Z4986,Z1180,Z1180⟩,⟨Z1924,(R (R Z5626 u39 39) u103 103),Z1924,Z1924⟩,⟨(R u56 Z2750 56),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z525,(R (R Z4339 u39 39) u103 103),Z525,Z525⟩,⟨Z1359,Z5129,Z1359,Z1359⟩,⟨(R u106 Z2179 106),Z6378,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7521 u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3536,Z7806,(R u1 Z44 1)⟩,⟨(R Z748 u16 16),(R (R Z4760 u39 39) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z5330 u84 84) u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2364 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z247,Z3823,Z247,Z247⟩,⟨Z1065,(R Z4911 u100 100),Z1065,Z1065⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5483 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z385,Z4102,Z385,Z385⟩,⟨Z1235,Z5024,Z1235,Z1235⟩,⟨Z1962,(R Z5708 u100 100),Z1962,Z1962⟩,⟨(R u56 Z2843 56),(R (R Z7449 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z548,Z4426,Z548,Z548⟩,⟨Z1390,(R (R Z5167 u39 39) u103 103),Z1390,Z1390⟩,⟨Z2211,(R (R Z6716 u16 16) u80 80),Z2211,Z2211⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),Z7612,(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3615,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z883,(R Z4788 u84 84),Z883,Z883⟩,⟨(R u93 Z1529 93),(R (R Z5363 u84 84) u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7053 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z286,Z3874,Z286,Z286⟩,⟨Z1122,(R Z4937 u84 84),Z1122,Z1122⟩,⟨(R (R Z1813 u100 100) u103 103),Z5533,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2612 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4209,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1293 93),(R Z5074 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2044 56),(R (R Z5970 u16 16) u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2946,(R (R Z7466 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z573,Z4519,Z573,Z573⟩,⟨Z1411,(R Z5212 u100 100),Z1411,Z1411⟩,⟨Z2238,(R (R Z6786 u16 16) u80 80),Z2238,Z2238⟩,⟨Z3357,(R Z7664 u24 24),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3649,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z944,Z4817,Z944,Z944⟩,⟨(R u93 Z1590 93),Z5419,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2494 49),Z7084,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z305,Z4007,Z305,Z305⟩,⟨Z1143,(R (R Z4958 u39 39) u103 103),Z1143,Z1143⟩,⟨Z1831,Z5589,Z1831,Z1831⟩,⟨(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R Z7416 u16 16) u80 80),(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R (R Z2677 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z496,(R (R Z4275 u84 84) u100 100),Z496,Z496⟩,⟨Z1341,Z5102,Z1341,Z1341⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R (R Z6301 u16 16) u24 24) u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R Z3049 u124 124),(R (R Z7484 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z601,Z4602,Z601,Z601⟩,⟨Z1427,Z5241,Z1427,Z1427⟩,⟨(R u106 Z2272 106),Z6812,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3424,Z7708,Z3424,Z3424⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37750 ok37750)
