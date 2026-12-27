import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s33727 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 8707908146763358076998) (lf 57349)) (node (lf 999903581552459918) (lf 10201169944) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140750441906352) (lf 1044920335634071572) (lf 140750441906352) (lf 140750441906352)) (node (lf 7852564549) (lf 738667308461096972) (lf 7852564549) (lf 7852564549))) (node (node (lf 13356032135) (lf 548880) (lf 13356032135) (lf 13356032135)) (node (lf 15772000427) (lf 116558836432926) (lf 15772000427) (lf 15772000427)) (node (lf 128106595131529) (lf 1130511269615927332) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960495) (lf 9076680871163843870740) (lf 7449960495) (lf 7449960495))) (node (node (lf 44531361898509) (lf 12080930868) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362477613) (lf 116560312827956) (lf 4362477613) (lf 4362477613)) (node (lf 7852433429) (lf 1130531062973005892) (lf 7852433429) (lf 7852433429)) (node (lf 17181884660) (lf 140749300564016) (lf 17181884660) (lf 17181884660))) (node (node (lf 100615985504407) (lf 954849988058529808) (lf 100615985504407) (lf 100615985504407)) (node (lf 516139) (lf 698139315498287116) (lf 516139) (lf 516139)) (node (lf 9224371956932425629850) (lf 81372987424776) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522847) (lf 9445669805729839185958) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597575) (lf 3178857) (lf 1597575) (lf 1597575)) (node (lf 10773348927598900822020) (lf 774704902915325980) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125907571875973) (lf 1130511268676403222) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986815079) (lf 91268994875406) (lf 7986815079) (lf 7986815079))) (node (node (lf 10268778629) (lf 774708756574732316) (lf 10268778629) (lf 10268778629)) (node (lf 97318390292621) (lf 7379562415175108132908) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551661581) (lf 137999849816102) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315726385) (lf 9445471638550141501462) (lf 7315726385) (lf 7315726385))) (node (node (lf 14161191059) (lf 12885450816) (lf 14161191059) (lf 14161191059)) (node (lf 8929043885775664726162) (lf 7822320312737077985344) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7986667591) (lf 1130533262130511942) (lf 7986667591) (lf 7986667591)) (node (lf 8657838145) (lf 135253084520516) (lf 8657838145) (lf 8657838145))) (node (node (lf 7896026205551489900678) (lf 11677319184) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056363) (lf 1130531059214909452) (lf 2056363) (lf 2056363)) (node (lf 6376054815) (lf 127552476479496) (lf 6376054815) (lf 6376054815)) (node (lf 3522861) (lf 9445615768031868780592) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630683653) (lf 3211639) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 864776895462899740) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14430036103) (lf 16845684774) (lf 14430036103) (lf 14430036103)) (node (lf 16577781959) (lf 8707908115977032499214) (lf 16577781959) (lf 16577781959))) (node (node (lf 42333143965709) (lf 10940039198) (lf 42333143965709) (lf 42333143965709)) (node (lf 61026184060971) (lf 8264952088618760306734) (lf 61026184060971) (lf 61026184060971)) (node (lf 16040648847) (lf 138000520904752) (lf 16040648847) (lf 16040648847)) (node (lf 16309182643) (lf 9445777883324803252246) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108257235091) (lf 14228676692) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322458773) (lf 123159530176596) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510272597) (lf 1098992668690514000) (lf 6510272597) (lf 6510272597)) (node (lf 3547567) (lf 135255500439656) (lf 3547567) (lf 3547567))) (node (node (lf 10268885140) (lf 116553870311440) (lf 10268885140) (lf 10268885140)) (node (lf 1564735) (lf 747682759824424974) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 8707745983091911983112) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3350935) (lf 9445840948013237714992) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 107212584452112) (lf 4764803079) (lf 4764803079)) (node (lf 15637733513) (lf 94568603549726) (lf 15637733513) (lf 15637733513)) (node (lf 7047028805) (lf 15973179502) (lf 7047028805) (lf 7047028805)) (node (lf 16040943819) (lf 135249863294996) (lf 16040943819) (lf 16040943819))) (node (node (lf 17043571204103) (lf 864786796906020910) (lf 17043571204103) (lf 17043571204103)) (node (lf 131403519221903) (lf 11677564974) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436416017) (lf 138001863180344) (lf 5436416017) (lf 5436416017)) (node (lf 7986896983) (lf 107763280150566) (lf 7986896983) (lf 7986896983))) (node (node (lf 7822230220957683957892) (lf 774704900767711248) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135801968320663) (lf 1130511267736879112) (lf 135801968320663) (lf 135801968320663)) (node (lf 778267) (lf 1108016360619688046) (lf 778267) (lf 778267)) (node (lf 3277077) (lf 8560181053094384680996) (lf 3277077) (lf 3277077))) (node (node (lf 121506572181645) (lf 94568200896536) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819226783) (lf 1098963530759962638) (lf 12819226783) (lf 12819226783)) (node (lf 1892547) (lf 8707529812508821061644) (lf 1892547) (lf 1892547)) (node (lf 3293511) (lf 9076689904751377694788) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548871) (lf 3539291) (lf 9445831952908610863174) (lf 548871)) (node (lf 352291) (lf 123155503644696) (lf 352291) (lf 352291)) (node (lf 680003) (lf 1130537656821645332) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 936825693676175372) (lf 16443580645) (lf 16443580645))) (node (node (lf 40133315338247) (lf 774708756306296856) (lf 40133315338247) (lf 40133315338247)) (node (lf 8633859947400709554314) (lf 7084333445201925619756) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044945627757707400) (lf 1062939682415673380) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040911023) (lf 90170020102166) (lf 16040911023) (lf 16040911023))) (node (node (lf 26939175837705) (lf 900819991971561526) (lf 26939175837705) (lf 26939175837705)) (node (lf 106114751783085) (lf 864791189114060854) (lf 106114751783085) (lf 106114751783085)) (node (lf 117112149942421) (lf 1130534361507938372) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056435) (lf 15570108472) (lf 2056435) (lf 2056435))) (node (node (lf 118209782161559) (lf 819749693805658128) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548467) (lf 16845471756) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 6124994647185017716744) (lf 6510321693) (lf 6510321693)) (node (lf 3260709) (lf 936845484885475376) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335443) (lf 3342697) (lf 1335443) (lf 1335443)) (node (lf 15369347237) (lf 6715398554930970476572) (lf 15369347237) (lf 15369347237)) (node (lf 1026930679425286276) (lf 1044920335768289302) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927751) (lf 108861181181966) (lf 7449927751) (lf 7449927751))) (node (node (lf 900803497552822404) (lf 900805692213452828) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130304812916909) (lf 105564659515436) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939109294114947084) (lf 1130512369261789222) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7047094321) (lf 7231916392896497319958) (lf 7047094321) (lf 7047094321))) (node (node (lf 1220629) (lf 13422362659) (lf 1220629) (lf 1220629)) (node (lf 33538930286629) (lf 8265096213702441074752) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038389123694614) (lf 1130537660177088582) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3187075) (lf 129755660517446) (lf 3187075) (lf 3187075))) (node (node (lf 31337759301653) (lf 12080021520) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575925) (lf 1098963530625744908) (lf 4362575925) (lf 4362575925)) (node (lf 15101321375) (lf 135249057988616) (lf 15101321375) (lf 15101321375)) (node (lf 3391797) (lf 8781541988576371720240) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (node (lf 15503581351) (lf 900805692481929244) (lf 15503581351) (lf 15503581351)) (node (lf 4899528773) (lf 2056248) (lf 4899528773) (lf 4899528773)) (node (lf 1908841) (lf 9445408587055846572052) (lf 1908841) (lf 1908841))) (node (node (lf 80999653353768227677749252) (lf 878297596391964716) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 61026049810471) (lf 819750794793762862) (lf 61026049810471) (lf 61026049810471)) (node (lf 1071978771065159822) (lf 1130512369932877872) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1675403390463279188) (lf 11006312484) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 99516339658901) (lf 15033720928) (lf 99516339658901) (lf 99516339658901)) (node (lf 1098977826827436180) (lf 1130481580922486792) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510272537) (lf 1130533264412213352) (lf 6510272537) (lf 6510272537)) (node (lf 3293449) (lf 140753327095916) (lf 3293449) (lf 3293449))) (node (node (lf 237595) (lf 14362001424) (lf 237595) (lf 237595)) (node (lf 532543) (lf 137998239203342) (lf 532543) (lf 532543)) (node (lf 942181) (lf 8707754990291166740488) (lf 942181) (lf 942181)) (node (lf 3506497) (lf 1062957271447273528) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617434119) (lf 94568939094032) (lf 2617434119) (lf 2617434119)) (node (lf 15637815433) (lf 95668115193886) (lf 15637815433) (lf 15637815433)) (node (lf 5436416009) (lf 16509747227) (lf 5436416009) (lf 5436416009)) (node (lf 7315742797) (lf 9002758786880050085908) (lf 7315742797) (lf 7315742797))) (node (node (lf 9961448974183116652550) (lf 900827139535339566) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781442908838841073806) (lf 7379517383576880857140) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728595) (lf 138002668585016) (lf 1728595) (lf 1728595)) (node (lf 13798700558169410289718) (lf 134151559610406) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 17044108140551) (lf 864776894657298448) (lf 17044108140551) (lf 17044108140551)) (node (lf 1107986125593821334) (lf 1130517864806744072) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810635) (lf 5239505895649074839560) (lf 1810635) (lf 1810635)) (node (lf 3424537) (lf 7231916401692590342182) (lf 3424537) (lf 3424537))) (node (node (lf 990895282651873420) (lf 7084360455804573614104) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11806208975238779568176) (lf 16845537300) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925283) (lf 90169349013516) (lf 1925283) (lf 1925283)) (node (lf 3457353) (lf 8781587035567761784900) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1106053) (lf 3473761) (lf 9445831958406169002064) (lf 1106053)) (node (lf 1400995) (lf 711654508132024348) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 738675561106538518) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 8560226075896518934540) (lf 15906676933) (lf 15906676933))) (node (node (lf 79791760533807327459983364) (lf 89620398833688) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 59926672416805) (lf 7822230229749414133804) (lf 59926672416805) (lf 59926672416805)) (node (lf 7181279307) (lf 1098968479434702884) (lf 7181279307) (lf 7181279307)) (node (lf 7449976913) (lf 107762206408726) (lf 7449976913) (lf 7449976913))) (node (node (lf 10035244958226898321416) (lf 12215148598) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1466419) (lf 109963377180726) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 1130538759554515012) (lf 134704470204565) (lf 134704470204565)) (node (lf 1720445434319454270) (lf 16509747256) (lf 1720445434319454270) (lf 1720445434319454270))) (node (node (lf 100615985488007) (lf 954857684640038928) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564851) (lf 792718755963994124) (lf 1564851) (lf 1564851)) (node (lf 15101305045) (lf 9445408580458776805384) (lf 15101305045) (lf 15101305045)) (node (lf 3211559) (lf 1153018270220484656) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 3408241) (lf 872488965) (lf 872488965)) (node (lf 99517413499013) (lf 95667980976156) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736550504451858498) (lf 1130534358420930582) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 6912794663) (lf 130851414065166) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 10469531676) (lf 13624254603) (lf 13624254603)) (node (lf 130303739076749) (lf 1008900880974053420) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027415695) (lf 1130531060959739942) (lf 14027415695) (lf 14027415695)) (node (lf 13577380158383141290032) (lf 882787994900561942) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 46731190542357) (lf 116561319460940) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987297813) (lf 13422395464) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804653068487) (lf 1153030366660919366) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260675) (lf 127557308317776) (lf 3260675) (lf 3260675))) (node (node (lf 3825410071) (lf 12214255632) (lf 3825410071) (lf 3825410071)) (node (lf 4094074909) (lf 1153006726154289164) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 7305658325498614562824) (lf 1843297) (lf 1843297)) (node (lf 3178809) (lf 8707800048277673082928) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (node (lf 100617059360903) (lf 1008892084881031196) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874311) (lf 13288824902) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241481) (lf 9932570644) (lf 15638241481) (lf 15638241481))) (node (node (lf 774704907278172292) (lf 94568939356204) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 91277957943850287122169894) (lf 7379562416274619760686) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750395977) (lf 1130531061630828592) (lf 53331750395977) (lf 53331750395977)) (node (lf 1675403389523623988) (lf 127554355527716) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 117110136316053) (lf 711652306021711888) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772698647) (lf 16845438984) (lf 31339772698647) (lf 31339772698647)) (node (lf 5704851481) (lf 1130537662458789992) (lf 5704851481) (lf 5704851481)) (node (lf 3162383) (lf 140753863966836) (lf 3162383) (lf 3162383))) (node (node (lf 1269907) (lf 7379400274593406222360) (lf 1269907) (lf 1269907)) (node (lf 4228243487) (lf 936833944174329870) (lf 4228243487) (lf 4228243487)) (node (lf 106994141370981130044981282) (lf 9002947931467330224136) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195205) (lf 1044943972181000248) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10134560903) (lf 100066497314832) (lf 10134560903) (lf 10134560903)) (node (lf 127554490237064) (lf 864777994974527518) (lf 127554490237064) (lf 127554490237064)) (node (lf 114912455614661) (lf 17181925504) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906717924) (lf 7674638249566820237332) (lf 15906717924) (lf 15906717924))) (node (node (lf 11745222795) (lf 13087653934) (lf 11745222795) (lf 11745222795)) (node (lf 1450033) (lf 105565196386356) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 138005084799032) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 107763951239216) (lf 16577781943) (lf 16577781943))) (node (node (lf 30238650327059) (lf 10469212176) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339772813337) (lf 1130533257969762312) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827019) (lf 630578718380752904) (lf 1827019) (lf 1827019)) (node (lf 3473693) (lf 9445525690541763067942) (lf 3473693) (lf 3473693))) (node (node (lf 10551960982613777399830) (lf 98966247473176) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11806492703664705568816) (lf 792718756500865044) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1876069) (lf 107761535320076) (lf 1876069) (lf 1876069)) (node (lf 3457357) (lf 8707908145663846449220) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597573) (lf 3162467) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 6641602571436743295004) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 792718756635082774) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 9445795892225754628108) (lf 15369543845) (lf 15369543845))) (node (node (lf 9740205143287027277828) (lf 10939990040) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 90673421238059478307651620) (lf 819749695282135084) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15772246155) (lf 1153011674963247140) (lf 15772246155) (lf 15772246155)) (node (lf 7449944113) (lf 130851950936086) (lf 7449944113) (lf 7449944113))) (node (node (lf 10035389090457605734408) (lf 105564055633984) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16308936883) (lf 8265105215404137693238) (lf 16308936883) (lf 16308936883)) (node (lf 1098995421161226388) (lf 1130517868967493702) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105473) (lf 127556503011396) (lf 2105473) (lf 2105473))) (node (node (lf 6715326495144419672198) (lf 900815587817930768) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1466539) (lf 1130511268005314572) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 9127264264) (lf 6510338135) (lf 6510338135)) (node (lf 3326247) (lf 8707746005082144538672) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3539315) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 98966515908636) (lf 1368103) (lf 1368103)) (node (lf 14430052551) (lf 1153059503383511062) (lf 14430052551) (lf 14430052551)) (node (lf 15638257831) (lf 9445471634152094990350) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 819744752982736926) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486540) (lf 8265105209906579554348) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966988943) (lf 1130534359494672422) (lf 14966988943) (lf 14966988943)) (node (lf 16443662547) (lf 9445615753738217619478) (lf 16443662547) (lf 16443662547))) (node (node (lf 46732801122309) (lf 1597516) (lf 46732801122309) (lf 46732801122309)) (node (lf 99517816152213) (lf 14227767372) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553951382) (lf 1062963871671484496) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3350935) (lf 135253889826896) (lf 3350935) (lf 3350935))) (node (node (lf 3825410057) (lf 12885426192) (lf 3825410057) (lf 3825410057)) (node (lf 12953559197) (lf 10403037198) (lf 12953559197) (lf 12953559197)) (node (lf 141302345474257) (lf 1152996279987929096) (lf 141302345474257) (lf 141302345474257)) (node (lf 3391803) (lf 8781695110963702595632) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1105927) (lf 3473791) (lf 1105927) (lf 1105927)) (node (lf 11208532105) (lf 123155772080156) (lf 11208532105) (lf 11208532105)) (node (lf 57729259986953) (lf 15570526312) (lf 57729259986953) (lf 57729259986953)) (node (lf 13355938164705535279146) (lf 127553281785876) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 774704907278172292) (lf 11543273516) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 97318524510375) (lf 105564793733166) (lf 97318524510375) (lf 97318524510375)) (node (lf 53331750395921) (lf 1130534360165761072) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443547829) (lf 135250937036836) (lf 16443547829) (lf 16443547829))) (node (node (lf 6641530511650192507012) (lf 900803493189845008) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 65424633159703) (lf 792718755695558664) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549291054011318296) (lf 1130534364192292972) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3408145) (lf 1153011673150717988) (lf 3408145) (lf 3408145))) (node (node (lf 10478164980977407000588) (lf 8264852997332330070040) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575599) (lf 1062934733740933134) (lf 12953575599) (lf 12953575599)) (node (lf 1876163) (lf 9445831918823750402056) (lf 1876163) (lf 1876163)) (node (lf 3162439) (lf 1153049056546455608) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208351879) (lf 5100560400) (lf 11208351879) (lf 11208351879)) (node (lf 3154485291) (lf 109961766567966) (lf 3154485291) (lf 3154485291)) (node (lf 114912455614601) (lf 1130500274499485732) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307833233580) (lf 1044916484390191124) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 11745353871) (lf 900818886352986164) (lf 11745353871) (lf 11745353871)) (node (lf 35737416622097) (lf 954862082686812212) (lf 35737416622097) (lf 35737416622097)) (node (lf 8929188018558074372242) (lf 1130512371275055172) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896681) (lf 129754184122416) (lf 16577896681) (lf 16577896681))) (node (node (lf 87421443301523) (lf 819741997224149008) (lf 87421443301523) (lf 87421443301523)) (node (lf 1405158271937331224) (lf 1130537656016338952) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 2056403) (lf 8707493781512778776584) (lf 2056403) (lf 2056403)) (node (lf 3408159) (lf 7674728331454972461094) (lf 3408159) (lf 3408159))) (node (node (lf 122606218043535) (lf 7822284261949826400280) (lf 122606218043535) (lf 122606218043535)) (node (lf 1153027620231151792) (lf 1130511268542185492) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047258149) (lf 129751768203276) (lf 7047258149) (lf 7047258149)) (node (lf 3424599) (lf 9445804930211334963268) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 8781713137456840015942) (lf 155653)) (node (lf 8191210140077751713934) (lf 116558433779736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 565315) (lf 1130533258775068692) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 7674638245168773726220) (lf 7852564517) (lf 7852564517))) (node (node (lf 7305658333200028598407) (lf 1597456) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745452171) (lf 8265105202209998159902) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035209) (lf 891802896575283236) (lf 128107132035209) (lf 128107132035209)) (node (lf 909415) (lf 8560181044298291658772) (lf 909415) (lf 909415))) (node (node (lf 26939175854089) (lf 12080144436) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288702993) (lf 117659824472116) (lf 3288702993) (lf 3288702993)) (node (lf 64327135043605) (lf 1062957274601717828) (lf 64327135043605) (lf 64327135043605)) (node (lf 16510779624) (lf 13153894456) (lf 16510779624) (lf 16510779624))) (node (node (lf 118208171548823) (lf 10603446288) (lf 118208171548823) (lf 118208171548823)) (node (lf 417835) (lf 1130484879725854732) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 8707529810309797806088) (lf 1810525) (lf 1810525)) (node (lf 3178789) (lf 8707908129171172032550) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204363) (lf 3211625) (lf 1204363) (lf 1204363)) (node (lf 88255274414894044026257412) (lf 7822194192156302082076) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125908377182341) (lf 1130512368188047382) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274567) (lf 96766553096206) (lf 7047274567) (lf 7047274567))) (node (node (lf 110511187370117) (lf 878296495806578716) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318390243469) (lf 864785691555921964) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947140) (lf 882796796832153638) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8657936433) (lf 6494001593950499291158) (lf 8657936433) (lf 8657936433))) (node (node (lf 12013723795) (lf 13087801408) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 109964048269376) (lf 1482805) (lf 1482805)) (node (lf 5839052823) (lf 1071965573368102982) (lf 5839052823) (lf 5839052823)) (node (lf 17248821441) (lf 140750642741316) (lf 17248821441) (lf 17248821441))) (node (node (lf 7896026205551422750854) (lf 864790088797028368) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056347) (lf 1062934733606715404) (lf 2056347) (lf 2056347)) (node (lf 778271) (lf 129751499767816) (lf 778271) (lf 778271)) (node (lf 3359023) (lf 7674737344151785357360) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 7822284264148849655836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466154191170060422) (lf 11812429872) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 9445831922122285285390) (lf 16577781927) (lf 16577781927))) (node (node (lf 42334217707533) (lf 10603749406) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941189316623) (lf 98967723868206) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071978771065159878) (lf 882802294390292528) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9224480056519836713138) (lf 9445831926520331796502) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516339626131) (lf 14362632278) (lf 99516339626131) (lf 99516339626131)) (node (lf 846776247694688404) (lf 123159664394326) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 5839167561) (lf 1130537660848177232) (lf 5839167561) (lf 5839167561)) (node (lf 3178761) (lf 140753058660456) (lf 3178761) (lf 3178761))) (node (node (lf 84122707067016) (lf 123151745384464) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362592311) (lf 1130494775464869902) (lf 4362592311) (lf 4362592311)) (node (lf 140752589668560) (lf 9445615746041636225032) (lf 140752589668560) (lf 140752589668560)) (node (lf 3375425) (lf 891820483057057848) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1543626759) (lf 85766403489808) (lf 1543626759) (lf 1543626759)) (node (lf 11879620745) (lf 7084333437505344225310) (lf 11879620745) (lf 11879620745)) (node (lf 4899512329) (lf 16846274670) (lf 4899512329) (lf 4899512329)) (node (lf 16040943787) (lf 140747421515796) (lf 16040943787) (lf 16040943787))) (node (node (lf 25840603766799) (lf 900815587817930787) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384938639) (lf 116559910174766) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223377) (lf 108862053597240) (lf 6510223377) (lf 6510223377)) (node (lf 7986896951) (lf 108862791794726) (lf 7986896951) (lf 7986896951))) (node (node (lf 7822230220957885309060) (lf 783712100156669968) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 855784546461073558) (lf 891797947497889800) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12765570287955020955674) (lf 1130538762373087342) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3162391) (lf 9445624768634053771300) (lf 3162391) (lf 3162391))) (node (node (lf 846763051944411276) (lf 7084333434206809341976) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 864796144030826654) (lf 1130537656418992142) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892515) (lf 82472767504396) (lf 1892515) (lf 1892515)) (node (lf 3342663) (lf 9445624786226239815748) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 8707908152260916215888) (lf 155659)) (node (lf 417827) (lf 6346391615862070296604) (lf 417827) (lf 417827)) (node (lf 1614019) (lf 1130538756333289492) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 1062926485121597452) (lf 15638241477) (lf 15638241477))) (node (node (lf 40133315338245) (lf 810737553325326360) (lf 40133315338245) (lf 40133315338245)) (node (lf 1417261) (lf 95669054717996) (lf 1417261) (lf 1417261)) (node (lf 1044949476249747592) (lf 1130533259848810532) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 131407344877742) (lf 91269531746326) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 44531361882121) (lf 900819985864613942) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953460911) (lf 7822284278442500816950) (lf 12953460911) (lf 12953460911)) (node (lf 134704470319253) (lf 1098986071620747332) (lf 134704470319253) (lf 134704470319253)) (node (lf 2056427) (lf 15838576696) (lf 2056427) (lf 2056427))) (node (node (lf 100615985488019) (lf 864785690750451728) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548459) (lf 738675560435449868) (lf 1548459) (lf 1548459)) (node (lf 6241820749) (lf 7305586267904576503816) (lf 6241820749) (lf 6241820749)) (node (lf 3309861) (lf 1044931877552980016) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3359083) (lf 1597587) (lf 1597587)) (node (lf 12148056197) (lf 7084333436405832597532) (lf 12148056197) (lf 12148056197)) (node (lf 8412670170696942895236) (lf 1130531059885998102) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 114358739402766) (lf 7449927719) (lf 7449927719))) (node (node (lf 1138699) (lf 107212853313564) (lf 1138699) (lf 1138699)) (node (lf 130304007577741) (lf 900814488574951468) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114897932) (lf 936839992360697894) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8657707057) (lf 7305703369191469744150) (lf 8657707057) (lf 8657707057))) (node (node (lf 15944596496403) (lf 13423108168) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339638464533) (lf 116561118134336) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116164807) (lf 1107994370387132486) (lf 135804116164807) (lf 135804116164807)) (node (lf 3195139) (lf 134153707094086) (lf 3195139) (lf 3195139))) (node (node (lf 1677910037) (lf 100060658843664) (lf 1677910037) (lf 1677910037)) (node (lf 4362575917) (lf 1130537656284774412) (lf 4362575917) (lf 4362575917)) (node (lf 1827031) (lf 140746616209416) (lf 1827031) (lf 1827031)) (node (lf 3424565) (lf 9076689893756261417008) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (node (lf 12282290311) (lf 7822320292945868685340) (lf 12282290311) (lf 12282290311)) (node (lf 57729259987013) (lf 13154607172) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621353597059760200) (lf 90169885884436) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 81000834017446539126980612) (lf 810742501865848876) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34637770711055) (lf 7822239238048180518958) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071978771065127054) (lf 936845489918836784) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1675403390463148084) (lf 107763145932836) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 117108525703317) (lf 15033172035) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857884217955877012) (lf 698139315229851656) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839069209) (lf 1071984265065775208) (lf 5839069209) (lf 5839069209)) (node (lf 3326217) (lf 135255903092846) (lf 3326217) (lf 3326217))) (node (node (lf 253979) (lf 15033171984) (lf 253979) (lf 253979)) (node (lf 4228309039) (lf 882790748645785614) (lf 4228309039) (lf 4228309039)) (node (lf 827427) (lf 9445624753240890982408) (lf 827427) (lf 827427)) (node (lf 3522881) (lf 1071964470836232248) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764917767) (lf 94562496643088) (lf 4764917767) (lf 4764917767)) (node (lf 96768164659336) (lf 98966650126366) (lf 96768164659336) (lf 96768164659336)) (node (lf 57729796874249) (lf 16510050422) (lf 57729796874249) (lf 57729796874249)) (node (lf 59930564993069) (lf 792714902036152340) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 9961448981879698046982) (lf 107214061273134) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8781505959783715651726) (lf 100067638165556) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839167571) (lf 138004279394360) (lf 5839167571) (lf 5839167571)) (node (lf 16577880279) (lf 135251071254566) (lf 16577880279) (lf 16577880279))) (node (node (lf 30238650343447) (lf 900805692213133328) (lf 30238650343447) (lf 30238650343447)) (node (lf 1107989974220062870) (lf 1044920334828765192) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056413) (lf 5460866824533992112136) (lf 2056413) (lf 2056413)) (node (lf 3375389) (lf 7305703377987562766374) (lf 3375389) (lf 3375389))) (node (node (lf 8117414155484147122316) (lf 7379508360984463310872) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96718788228421268288241712) (lf 738675560972320788) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990851) (lf 91268860657676) (lf 1990851) (lf 1990851)) (node (lf 3375437) (lf 9002947964452679057476) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 8781713156148537688168) (lf 1138821)) (node (lf 1466531) (lf 7822131141761518780444) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 1130493676490096662) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 8707800028486463782924) (lf 15906676901) (lf 15906676901))) (node (node (lf 9740205138888510980100) (lf 107212584878104) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 59926672416781) (lf 8264952087519248678956) (lf 59926672416781) (lf 59926672416781)) (node (lf 5167996939) (lf 1130537657895387172) (lf 5167996939) (lf 5167996939)) (node (lf 7449976881) (lf 108861718052886) (lf 7449976881) (lf 7449976881))) (node (node (lf 10035389073414974177288) (lf 12214362166) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3691421747) (lf 954863182198439990) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364932) (lf 1153029267149291588) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1720445434319323198) (lf 17180917816) (lf 1720445434319323198) (lf 1720445434319323198))) (node (node (lf 118208171532423) (lf 11543085072) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564843) (lf 85221546852364) (lf 1564843) (lf 1564843)) (node (lf 15101304989) (lf 90169080578056) (lf 15101304989) (lf 15101304989)) (node (lf 3227943) (lf 7305793455477668479024) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409359877) (lf 3441009) (lf 1409359877) (lf 1409359877)) (node (lf 125906229502117) (lf 7379508363183486566428) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027664485213765386246) (lf 1130537656955863062) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040927463) (lf 134149948997646) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 13087506460) (lf 11476787339) (lf 11476787339)) (node (lf 6936768500368374268044) (lf 11543347244) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966988999) (lf 1062940781927301158) (lf 14966988999) (lf 14966988999)) (node (lf 7986913395) (lf 936831191234314262) (lf 7986913395) (lf 7986913395))) (node (node (lf 46732801155093) (lf 117660831105100) (lf 46732801155093) (lf 46732801155093)) (node (lf 93089501971846011145191444) (lf 116561655005256) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804116066455) (lf 1153059506604736582) (lf 135804116066455) (lf 135804116066455)) (node (lf 3285391) (lf 129756331606096) (lf 3285391) (lf 3285391))) (node (node (lf 31337759285257) (lf 900825483422728208) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094009373) (lf 1130484879860072462) (lf 4094009373) (lf 4094009373)) (node (lf 8657838161) (lf 9445480638052814864392) (lf 8657838161) (lf 8657838161)) (node (lf 3211577) (lf 9002947953457562779696) (lf 3211577) (lf 3211577)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 127005875364007) (lf 10469605404) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453641) (lf 16845946950) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908965) (lf 107762072190996) (lf 1908965) (lf 1908965))) (node (node (lf 85771370446980) (lf 107213927055404) (lf 85771370446980) (lf 85771370446980)) (node (lf 91277957880799342247591950) (lf 864786791067549742) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5436448841) (lf 1062946279485440048) (lf 5436448841) (lf 5436448841)) (node (lf 16443662549) (lf 129753378816036) (lf 16443662549) (lf 16443662549))) (node (node (lf 99516339626117) (lf 774702701744422928) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424767508519) (lf 738675560167014408) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510157849) (lf 1108013062084804712) (lf 6510157849) (lf 6510157849)) (node (lf 3244303) (lf 140753998184566) (lf 3244303) (lf 3244303))) (node (node (lf 1269899) (lf 85772107743256) (lf 1269899) (lf 1269899)) (node (lf 516143) (lf 1130517865209397262) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 9445669789237164769288) (lf 1892581) (lf 1892581)) (node (lf 3227973) (lf 1153030364848504888) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208302727) (lf 105564055535632) (lf 11208302727) (lf 11208302727)) (node (lf 127555161342088) (lf 7822284265248361283614) (lf 127555161342088) (lf 127555161342088)) (node (lf 128106595147973) (lf 747687708499165220) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307833233580) (lf 8707655917696434176020) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 96217938911367) (lf 819754099167117364) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737416622125) (lf 7822320306140008218676) (lf 35737416622125) (lf 35737416622125)) (node (lf 16309215443) (lf 138005219033144) (lf 16309215443) (lf 16309215443)) (node (lf 16577650871) (lf 108863462883376) (lf 16577650871) (lf 16577650871))) (node (node (lf 47832447049751) (lf 774706000279355408) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558553) (lf 1071941932593037320) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056415) (lf 7231754255613330292744) (lf 2056415) (lf 2056415)) (node (lf 3490077) (lf 882796790993584166) (lf 3490077) (lf 3490077))) (node (node (lf 10551960982613777399822) (lf 8264961083723387158552) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11806492703664571351088) (lf 1130500273425743892) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7315726437) (lf 108861046964236) (lf 7315726437) (lf 7315726437)) (node (lf 3539277) (lf 9076843027138708570180) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1138823) (lf 3195235) (lf 1138823) (lf 1138823)) (node (lf 10773132750418740527108) (lf 6715389547731715719196) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97926681115941660810297348) (lf 1130500273559961622) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041038983332) (lf 82472901722126) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10268778631) (lf 10201096216) (lf 10268778631) (lf 10268778631)) (node (lf 90673421184014633310388236) (lf 7822239236948668891180) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 59928820162629) (lf 1153059504323035172) (lf 59928820162629) (lf 59928820162629)) (node (lf 8657952817) (lf 134150485868566) (lf 8657952817) (lf 8657952817))) (node (node (lf 1543675923) (lf 105558217089088) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 117659958689846) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 1044943975603830854) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1056865) (lf 129755526299716) (lf 1056865) (lf 1056865))) (node (node (lf 7895918115861830975622) (lf 95662612267024) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466523) (lf 891797947766325260) (lf 1466523) (lf 1466523)) (node (lf 794719) (lf 107761266884616) (lf 794719) (lf 794719)) (node (lf 3375405) (lf 8781532981377116962864) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483134469) (lf 3195253) (lf 2483134469) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 819740899189112860) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13490512007) (lf 11007123492) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 8560081961807954444302) (lf 16577847527) (lf 16577847527))) (node (node (lf 24740957888523) (lf 900806791725080606) (lf 24740957888523) (lf 24740957888523)) (node (lf 8707709974640019669132) (lf 117659287601196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040730767) (lf 1130537658029604902) (lf 16040730767) (lf 16040730767)) (node (lf 16443662515) (lf 9445624760937472376854) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980840614172431630340) (lf 963886874261880899) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322573461) (lf 14362001484) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108003719927611542) (lf 1130533262801600592) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3449251) (lf 140751448047696) (lf 3449251) (lf 3449251))) (node (node (lf 10330428896601853558792) (lf 109956263641104) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12685058221) (lf 16845488142) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942032) (lf 7305793433487435923464) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3473723) (lf 9076843016143592292400) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1006706695) (lf 3506559) (lf 1006706695) (lf 1006706695)) (node (lf 15637733541) (lf 6641602572536254922782) (lf 15637733541) (lf 15637733541)) (node (lf 5436416069) (lf 16846225512) (lf 5436416069) (lf 5436416069)) (node (lf 16040960235) (lf 129752305074196) (lf 16040960235) (lf 16040960235))) (node (node (lf 94568470126724) (lf 13087637548) (lf 94568470126724) (lf 94568470126724)) (node (lf 97318524477583) (lf 109962840309806) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436448785) (lf 1130537658700693552) (lf 5436448785) (lf 5436448785)) (node (lf 16443416757) (lf 140748495257636) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822122132367603810436) (lf 83567984181264) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93696104730989123407855654) (lf 1130500272620437512) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778333) (lf 1130537662727225452) (lf 778333) (lf 778333)) (node (lf 3457297) (lf 7305793448880598712356) (lf 3457297) (lf 3457297))) (node (node (lf 10478164998020038606868) (lf 86871619387416) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575583) (lf 1130533258372415502) (lf 12953575583) (lf 12953575583)) (node (lf 1876131) (lf 78074720927756) (lf 1876131) (lf 1876131)) (node (lf 3211591) (lf 7674737355146901635140) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355835527) (lf 13086851088) (lf 13355835527) (lf 13355835527)) (node (lf 7181033515) (lf 954849988058906654) (lf 7181033515) (lf 7181033515)) (node (lf 128106595147913) (lf 90170355810340) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906668716) (lf 1153002877057695764) (lf 15906668716) (lf 15906668716))) (node (node (lf 783713206178758790) (lf 98966985867316) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362477615) (lf 12080218164) (lf 4362477615) (lf 4362477615)) (node (lf 1744981) (lf 936856485035114564) (lf 1744981) (lf 1744981)) (node (lf 17249001705) (lf 130853695766576) (lf 17249001705) (lf 17249001705))) (node (node (lf 100615582834835) (lf 864777994168942608) (lf 100615582834835) (lf 100615582834835)) (node (lf 1405158271937314840) (lf 1130538755527983112) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1728667) (lf 8781280757807751200776) (lf 1728667) (lf 1728667)) (node (lf 3440927) (lf 8560172046994641551398) (lf 3440927) (lf 3440927))) (node (node (lf 855771350710796430) (lf 105563317338136) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 140750441922748) (lf 891797948303196180) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852630117) (lf 134149814779916) (lf 7852630117) (lf 7852630117)) (node (lf 3490135) (lf 9445831951809099235396) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 90119) (lf 3473755) (lf 9445795924111591833670) (lf 90119)) (node (lf 303139) (lf 8265105198911463276568) (lf 303139) (lf 303139)) (node (lf 581699) (lf 1071941933398343700) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 8707655913298387664908) (lf 6778560549) (lf 6778560549))) (node (node (lf 1122313) (lf 734172511369134104) (lf 1122313) (lf 1122313)) (node (lf 15772016811) (lf 117658348077086) (lf 15772016811) (lf 15772016811)) (node (lf 1044949476249747652) (lf 1130512369127571492) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 909359) (lf 9445669795834234535956) (lf 909359) (lf 909359))) (node (node (lf 44531361898505) (lf 13087703092) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362477585) (lf 123157382692916) (lf 4362477585) (lf 4362477585)) (node (lf 102762974726246480931749908) (lf 1130533261996294212) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17181884648) (lf 13288128568) (lf 17181884648) (lf 17181884648))) (node (node (lf 100615582834823) (lf 783720896249823248) (lf 100615582834823) (lf 100615582834823)) (node (lf 11584834534455200006170) (lf 698140415009931276) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510321749) (lf 9445399573259522048008) (lf 6510321749) (lf 6510321749)) (node (lf 3195173) (lf 882802288551723056) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 3260777) (lf 1335435) (lf 1335435)) (node (lf 12148121765) (lf 94568469331996) (lf 12148121765) (lf 12148121765)) (node (lf 1026937276696404162) (lf 936833944711200790) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047274535) (lf 9529917454) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490004101) (lf 878297595318222876) (lf 13490004101) (lf 13490004101)) (node (lf 130304007577765) (lf 7822284272944942678060) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344237589254090412032012) (lf 1130511269750145062) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315529777) (lf 7305658333195195957270) (lf 7315529777) (lf 7315529777))) (node (node (lf 14161207443) (lf 954873077803057219) (lf 14161207443) (lf 14161207443)) (node (lf 31339638579237) (lf 954868679756578880) (lf 31339638579237) (lf 31339638579237)) (node (lf 7986667543) (lf 1130534361642156102) (lf 7986667543) (lf 7986667543)) (node (lf 17248813248) (lf 114362497499206) (lf 17248813248) (lf 17248813248))) (node (node (lf 1253401) (lf 98961147199504) (lf 1253401) (lf 1253401)) (node (lf 9224227824150015983770) (lf 1130533258238197772) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321431) (lf 130851011411976) (lf 15101321431) (lf 15101321431)) (node (lf 3457327) (lf 8560181059691454447664) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9463472261) (lf 3277175) (lf 9463472261) (lf 9463472261)) (node (lf 12282355879) (lf 8265006121918684200988) (lf 12282355879) (lf 12282355879)) (node (lf 1646665) (lf 458779) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 82473304375316) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740957888517) (lf 13087522846) (lf 24740957888517) (lf 24740957888517)) (node (lf 61026184060967) (lf 7084369475098456277038) (lf 61026184060967) (lf 61026184060967)) (node (lf 999913480043151502) (lf 1130511270421233712) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2007157) (lf 91270471270436) (lf 2007157) (lf 2007157))) (node (node (lf 117108525670547) (lf 14362001475) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098981675319574692) (lf 698134917183275016) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5839167513) (lf 1130538760359821392) (lf 5839167513) (lf 5839167513)) (node (lf 3211529) (lf 134156257230956) (lf 3211529) (lf 3211529))) (node (node (lf 10268885128) (lf 622608) (lf 10268885128) (lf 10268885128)) (node (lf 4362592303) (lf 792718756098211854) (lf 4362592303) (lf 4362592303)) (node (lf 140752589652176) (lf 7674737322161552801800) (lf 140752589652176) (lf 140752589652176)) (node (lf 3408193) (lf 936856480001851448) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617368583) (lf 107212852920336) (lf 2617368583) (lf 2617368583)) (node (lf 15637815461) (lf 783713201681711134) (lf 15637815461) (lf 15637815461)) (node (lf 57729259970569) (lf 16375832692) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224444023324234301610) (lf 7231862348601457147924) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 25840603750407) (lf 900815593925050414) (lf 25840603750407) (lf 25840603750407)) (node (lf 7010555477762724118670) (lf 117659421818926) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15101206729) (lf 138001997414456) (lf 15101206729) (lf 15101206729)) (node (lf 7986798647) (lf 114360350015526) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 810733698323546128) (lf 1237015) (lf 1237015)) (node (lf 1107989974220161190) (lf 1130512367248523272) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827037) (lf 1153052356893474926) (lf 1827037) (lf 1827037)) (node (lf 3277079) (lf 8707908128071660404772) (lf 3277079) (lf 3277079))) (node (node (lf 990878240020267148) (lf 7822203197156533583896) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1581121) (lf 1130538755930636302) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 675616913677795340) (lf 1990891) (lf 1990891)) (node (lf 3408201) (lf 8560226106682844512324) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 286739) (lf 3375457) (lf 9003056057440805912656) (lf 286739)) (node (lf 1351843) (lf 6420178592157042720796) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 1153006726691160084) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 7674728317161321299980) (lf 15638241445) (lf 15638241445))) (node (node (lf 40133852274697) (lf 819744752580083736) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926403964965) (lf 7084360466799689891884) (lf 59926403964965) (lf 59926403964965)) (node (lf 1044949476249731208) (lf 1071946881670430756) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449976937) (lf 96767089967126) (lf 7449976937) (lf 7449976937))) (node (node (lf 44533509398541) (lf 900827140072210486) (lf 44533509398541) (lf 44533509398541)) (node (lf 12953460909) (lf 7896071254737473241142) (lf 12953460909) (lf 12953460909)) (node (lf 134705007206597) (lf 1130537660042870852) (lf 134705007206597) (lf 134705007206597)) (node (lf 8658018415) (lf 15972810808) (lf 8658018415) (lf 8658018415))) (node (node (lf 118208171532435) (lf 900814488306286608) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548443) (lf 747682759690207244) (lf 1548443) (lf 1548443)) (node (lf 6241820701) (lf 7674521149379438624776) (lf 6241820701) (lf 6241820701)) (node (lf 3326245) (lf 1062946276330897456) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369412773) (lf 7822203199355556839452) (lf 15369412773) (lf 15369412773)) (node (lf 1026937276495052932) (lf 1130533258909286422) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986798663) (lf 127552879132686) (lf 7986798663) (lf 7986798663))) (node (node (lf 1006739467) (lf 954848888547205148) (lf 1006739467) (lf 1006739467)) (node (lf 103915460010125) (lf 109962706092076) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027415751) (lf 1130517866820010022) (lf 14027415751) (lf 14027415751)) (node (lf 13577380159482921353264) (lf 9076590800270807924758) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 29139004465171) (lf 13422362691) (lf 29139004465171) (lf 29139004465171)) (node (lf 64325255864357) (lf 117660629778496) (lf 64325255864357) (lf 64325255864357)) (node (lf 118211661586583) (lf 1130538759688732742) (lf 118211661586583) (lf 118211661586583)) (node (lf 3219847) (lf 135253218738246) (lf 3219847) (lf 3219847))) (node (node (lf 31337759301641) (lf 954863182198259728) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362575901) (lf 1107970729880502284) (lf 4362575901) (lf 4362575901)) (node (lf 14967038111) (lf 8707601867903835865096) (lf 14967038111) (lf 14967038111)) (node (lf 3359031) (lf 9445624775231123537968) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 15503646887) (lf 109961632350236) (lf 15503646887) (lf 15503646887)) (node (lf 40136939708425) (lf 16845930564) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257865) (lf 91269397528596) (lf 15638257865) (lf 15638257865))) (node (node (lf 95118293049483) (lf 819749701120606252) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026049777679) (lf 8264961095818015064110) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071978770662473870) (lf 1130517867491098672) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13724904574675183108148) (lf 108862657576996) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 99516071190661) (lf 15033983072) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098981675319459988) (lf 1130485978969063432) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510256201) (lf 1130534363923857512) (lf 6510256201) (lf 6510256201)) (node (lf 3195149) (lf 140753461313646) (lf 3195149) (lf 3195149))) (node (node (lf 1286299) (lf 6420169582758764707864) (lf 1286299) (lf 1286299)) (node (lf 4228309023) (lf 1130511268139532302) (lf 4228309023) (lf 4228309023)) (node (lf 942183) (lf 8560226073697495678984) (lf 942183) (lf 942183)) (node (lf 3547567) (lf 1107993268392067128) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 107213926793232) (lf 4765048839) (lf 4765048839)) (node (lf 127555161342116) (lf 8264961087021922041886) (lf 127555161342116) (lf 127555161342116)) (node (lf 7047028745) (lf 16846340214) (lf 7047028745) (lf 7047028745)) (node (lf 7315693645) (lf 7231916391796985692180) (lf 7315693645) (lf 7315693645))) (node (node (lf 96217938911371) (lf 11678277678) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959783715618958) (lf 7822284277342989189172) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430150867) (lf 138004547862584) (lf 14430150867) (lf 14430150867)) (node (lf 16577880247) (lf 140748629475366) (lf 16577880247) (lf 16577880247))) (node (node (lf 47830836387863) (lf 954848888546885648) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653868811560468630) (lf 1130531058946473992) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810587) (lf 76974940848136) (lf 1810587) (lf 1810587)) (node (lf 3391773) (lf 8560081975002093977638) (lf 3391773) (lf 3391773))) (node (node (lf 1302559) (lf 7822230218754297856024) (lf 1302559) (lf 1302559)) (node (lf 11806492703664705601592) (lf 1130493676355878932) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990819) (lf 96766418878476) (lf 1990819) (lf 1990819)) (node (lf 3391821) (lf 9076734940747651481668) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 9003074085033454960744) (lf 1204357)) (node (lf 1351717) (lf 86871887822876) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 747682760361295894) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 9445669791436188024844) (lf 16443547845) (lf 16443547845))) (node (node (lf 9740205143286557491204) (lf 954846689523949592) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926403915789) (lf 98967589650476) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925323) (lf 1107975678689460260) (lf 1925323) (lf 1925323)) (node (lf 8657952873) (lf 114359276273686) (lf 8657952873) (lf 8657952873))) (node (node (lf 10035389090457605750796) (lf 13087719478) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12282405043) (lf 12214435894) (lf 12282405043) (lf 12282405043)) (node (lf 990909030104334484) (lf 1153059506470518852) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1720445433782452286) (lf 108864805060676) (lf 1720445433782452286) (lf 1720445433782452286))) (node (node (lf 118209782210711) (lf 819750793317302288) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564827) (lf 137998104985612) (lf 1564827) (lf 1564827)) (node (lf 14832803997) (lf 91268592222216) (lf 14832803997) (lf 14832803997)) (node (lf 3260711) (lf 7674728336952530599984) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483101701) (lf 3457393) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436549) (lf 810733699934355484) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736542807803314182) (lf 1130538756467507222) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577798375) (lf 135249460641806) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 783715955963707422) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488486564) (lf 8265096202707324796972) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040730823) (lf 1130533259983028262) (lf 16040730823) (lf 16040730823)) (node (lf 13651122103080490516530) (lf 1044917583901818902) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 29139004465157) (lf 1335372) (lf 29139004465157) (lf 29139004465157)) (node (lf 93091568025198314593337380) (lf 117661166649416) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553951430) (lf 1044949473161969744) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3293443) (lf 130855843250256) (lf 3293443) (lf 3293443))) (node (node (lf 1677893641) (lf 105558217064464) (lf 1677893641) (lf 1677893641)) (node (lf 12953559221) (lf 698140415144149006) (lf 12953559221) (lf 12953559221)) (node (lf 12987084341976450695248) (lf 882780298319167496) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3277113) (lf 9445669811227397324848) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 13221666949) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 116558702215196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047028807) (lf 13959913552) (lf 7047028807) (lf 7047028807)) (node (lf 1908937) (lf 108861583835156) (lf 1908937) (lf 1908937))) (node (node (lf 94567463469188) (lf 954857684640038947) (lf 94567463469188) (lf 94567463469188)) (node (lf 91277957943850287122169870) (lf 7822284274044454305838) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535388905489) (lf 1130533260654116912) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443662517) (lf 130852890460196) (lf 16443662517) (lf 16443662517))) (node (node (lf 117108525670533) (lf 783709901133381648) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424767508503) (lf 1130493675550572552) (lf 65424767508503) (lf 65424767508503)) (node (lf 1549291054145634328) (lf 1130538761970434152) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3326223) (lf 8707655926492527198244) (lf 3326223) (lf 3326223))) (node (node (lf 1286173) (lf 6420178589958019465240) (lf 1286173) (lf 1286173)) (node (lf 516127) (lf 1044920335231418382) (lf 516127) (lf 516127)) (node (lf 1925349) (lf 8707908112678497615880) (lf 1925349) (lf 1925349)) (node (lf 3293509) (lf 1062963868517138488) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355786375) (lf 105557613084688) (lf 13355786375) (lf 13355786375)) (node (lf 127555161325704) (lf 8265006123018195828766) (lf 127555161325704) (lf 127555161325704)) (node (lf 110514274869385) (lf 1130494776941264932) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307833233580) (lf 882786895388934164) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10671480967) (lf 864790095440904244) (lf 10671480967) (lf 10671480967)) (node (lf 26941189365777) (lf 7896107282434980642868) (lf 26941189365777) (lf 26941189365777)) (node (lf 14430134419) (lf 140747891277880) (lf 14430134419) (lf 14430134419)) (node (lf 1112522164304265398) (lf 114361021104176) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 84023517438318590189256710) (lf 783713199668314128) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737953542169) (lf 1130534357481406472) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826971) (lf 7305541231908302716936) (lf 1826971) (lf 1826971)) (node (lf 3522845) (lf 1153012772662345766) (lf 3522845) (lf 3522845))) (node (node (lf 86441664369572064459407374) (lf 100065759117336) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 141300197744817) (lf 137998641856532) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852597349) (lf 114358605185036) (lf 7852597349) (lf 7852597349)) (node (lf 3424597) (lf 8781713136357328388164) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204359) (lf 3309923) (lf 1204359) (lf 1204359)) (node (lf 10773348927599370608674) (lf 7084324429206577840156) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 97926681115943859833552900) (lf 137998776074262) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 9445408583757311688718) (lf 1892455) (lf 1892455))) (node (node (lf 110511187370119) (lf 13087473688) (lf 110511187370119) (lf 110511187370119)) (node (lf 90673421238059478307651596) (lf 8264961094718503436332) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388872717) (lf 792724804284579878) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449747505) (lf 135249997512726) (lf 7449747505) (lf 7449747505))) (node (node (lf 10134659219) (lf 12885426211) (lf 10134659219) (lf 10134659219)) (node (lf 16308953267) (lf 123157516910646) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269653250196) (lf 1130531063107223622) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1056833) (lf 130855037943876) (lf 1056833) (lf 1056833))) (node (node (lf 7896026205551489900690) (lf 954858784151683088) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 2056371) (lf 936833944040112140) (lf 2056371) (lf 2056371)) (node (lf 6510338079) (lf 108860778528776) (lf 6510338079) (lf 6510338079)) (node (lf 3391789) (lf 9002893910262034235440) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630618117) (lf 3277173) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912193109418018) (lf 8264961085922410414108) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 118210990497927) (lf 16845668388) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911047) (lf 8707655914397899292686) (lf 16040911047) (lf 16040911047))) (node (node (lf 42333143932939) (lf 107212987531294) (lf 42333143932939) (lf 42333143932939)) (node (lf 8707709976289488437388) (lf 123156845821996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13624729743) (lf 1130538757541249062) (lf 13624729743) (lf 13624729743)) (node (lf 16577880275) (lf 9445669796933746163734) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321931657363) (lf 14228414548) (lf 86321931657363) (lf 86321931657363)) (node (lf 103915996881045) (lf 15033172044) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108007568553853078) (lf 1071971070926241872) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3482023) (lf 129757942218856) (lf 3482023) (lf 3482023))) (node (node (lf 84122774184073) (lf 963880277192015888) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058205) (lf 738675560569667598) (lf 12685058205) (lf 12685058205)) (node (lf 123709958095056) (lf 7674728314962298044424) (lf 123709958095056) (lf 123709958095056)) (node (lf 3506491) (lf 9003074054247129382960) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1543577607) (lf 3539327) (lf 1543577607) (lf 1543577607)) (node (lf 11879637129) (lf 7084324430306089467934) (lf 11879637129) (lf 11879637129)) (node (lf 57729796874309) (lf 15838961772) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 130851816718356) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 810743601377476654) (lf 1171471) (lf 1171471)) (node (lf 131403519221927) (lf 954858784151928878) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510223433) (lf 1130538758212337712) (lf 6510223433) (lf 6510223433)) (node (lf 1103514964915290292) (lf 96768163708966) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7822230220957885309074) (lf 10200743952) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93696104730989123407855638) (lf 137997836550152) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761931) (lf 1099009161364930670) (lf 761931) (lf 761931)) (node (lf 3490065) (lf 8560172045895129923620) (lf 3490065) (lf 3490065))) (node (node (lf 10478164998020038606860) (lf 774702703892070424) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819292335) (lf 1071941932995690510) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 5534689831825006821388) (lf 1925351) (lf 1925351)) (node (lf 3227975) (lf 8560181070686570725444) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208417415) (lf 116553870237712) (lf 11208417415) (lf 11208417415)) (node (lf 11745468587) (lf 1008893184392658974) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035269) (lf 137999715598372) (lf 128107132035269) (lf 128107132035269)) (node (lf 1957999) (lf 7305793440084505690132) (lf 1957999) (lf 1957999))) (node (node (lf 9346855575561) (lf 954862087988478004) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288719377) (lf 7896161325630509187124) (lf 3288719377) (lf 3288719377)) (node (lf 7852433477) (lf 1130517868833275972) (lf 7852433477) (lf 7852433477)) (node (lf 17248985321) (lf 134152230699056) (lf 17248985321) (lf 17248985321))) (node (node (lf 118207768879251) (lf 900806791724777488) (lf 118207768879251) (lf 118207768879251)) (node (lf 516157) (lf 1153059502443986952) (lf 516157) (lf 516157)) (node (lf 2056395) (lf 9445363544462503018504) (lf 2056395) (lf 2056395)) (node (lf 3473695) (lf 9445615762534310641702) (lf 3473695) (lf 3473695))) (node (node (lf 999886538786652302) (lf 7822320290746845429784) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1153027620231151792) (lf 1130512368053829652) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7315693637) (lf 135249326424076) (lf 7315693637) (lf 7315693637)) (node (lf 3211609) (lf 8560226107782356140102) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 286727) (lf 3490139) (lf 9445804931310846591046) (lf 286727)) (node (lf 319523) (lf 117657945423896) (lf 319523) (lf 319523)) (node (lf 614467) (lf 1130534358286712852) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 882782497342423052) (lf 15906709733) (lf 15906709733))) (node (node (lf 13745036271623) (lf 702645109250031640) (lf 13745036271623) (lf 13745036271623)) (node (lf 15771984011) (lf 123155906297886) (lf 15771984011) (lf 15771984011)) (node (lf 936859236700815496) (lf 1044925283906158628) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040943791) (lf 8707908119275567382548) (lf 16040943791) (lf 16040943791))) (node (node (lf 44533509398543) (lf 864791194952532022) (lf 44533509398543) (lf 44533509398543)) (node (lf 11879702701) (lf 7379562420672666271798) (lf 11879702701) (lf 11879702701)) (node (lf 134704470319301) (lf 1071964473856475204) (lf 134704470319301) (lf 134704470319301)) (node (lf 17181868264) (lf 13959299128) (lf 17181868264) (lf 17181868264))) (node (node (lf 118207768879239) (lf 810742494416699408) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564861) (lf 10403020812) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 82472499068936) (lf 6510321741) (lf 6510321741)) (node (lf 3227941) (lf 891809487940681776) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 3309929) (lf 1597579) (lf 1597579)) (node (lf 11611185285) (lf 6641611578635998052380) (lf 11611185285) (lf 11611185285)) (node (lf 954873085387358340) (lf 1130517865746268182) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7986864231) (lf 107761669537806) (lf 7986864231) (lf 7986864231))) (node (node (lf 13490135177) (lf 819744752848519196) (lf 13490135177) (lf 13490135177)) (node (lf 103915728511117) (lf 7896071249239915102252) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827885064449117683724) (lf 891803996086911014) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8657903665) (lf 792716001547780118) (lf 8657903665) (lf 8657903665))) (node (node (lf 7748434236364146507923) (lf 963880284506996808) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638579221) (lf 12885524544) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426780905495) (lf 1098987171132375110) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162371) (lf 127556637229126) (lf 3162371) (lf 3162371))) (node (node (lf 13745439023113) (lf 954862082686615568) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548349) (lf 1071941932861472780) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 134149546344456) (lf 1843423) (lf 1843423)) (node (lf 3506479) (lf 8707755012281399296048) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10000343173) (lf 3342711) (lf 10000343173) (lf 10000343173)) (node (lf 11745419399) (lf 105563585773596) (lf 11745419399) (lf 11745419399)) (node (lf 44535120453701) (lf 1269816) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 6493929535256949604372) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42334217805837) (lf 783720904101576748) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026184060943) (lf 7379517380278345973806) (lf 61026184060943) (lf 61026184060943)) (node (lf 1071971074081079438) (lf 891809493645049904) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 64328208916533) (lf 96768029491236) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 86321931657349) (lf 14362894422) (lf 86321931657349) (lf 86321931657349)) (node (lf 1098981675319574676) (lf 698136016694919176) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510272585) (lf 1062977065811017832) (lf 6510272585) (lf 6510272585)) (node (lf 3260681) (lf 135255768875116) (lf 3260681) (lf 3260681))) (node (node (lf 10268868744) (lf 14227767312) (lf 10268868744) (lf 10268868744)) (node (lf 4362592287) (lf 85221681070094) (lf 4362592287) (lf 4362592287)) (node (lf 843877) (lf 8560181037701221892104) (lf 843877) (lf 843877)) (node (lf 3473729) (lf 1044942872669356088) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4764852231) (lf 107212987154448) (lf 4764852231) (lf 4764852231)) (node (lf 15637717129) (lf 8264925058224903012382) (lf 15637717129) (lf 15637717129)) (node (lf 7047094345) (lf 16846323828) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 7231871355800711905300) (lf 1941613) (lf 1941613))) (node (node (lf 81604190059559036492267526) (lf 900815587818102830) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781505959783715651750) (lf 123156980039726) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15034097864) (lf 114359611818040) (lf 15034097864) (lf 15034097864)) (node (lf 7986667575) (lf 130853024677926) (lf 7986667575) (lf 7986667575))) (node (node (lf 17044108140563) (lf 819740897712504848) (lf 17044108140563) (lf 17044108140563)) (node (lf 1107989974220161174) (lf 936833943771676680) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810643) (lf 1130538762775740532) (lf 1810643) (lf 1810643)) (node (lf 3326231) (lf 792724797640802342) (lf 3326231) (lf 3326231))) (node (node (lf 990895282651873428) (lf 95667712540696) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 70922862534705) (lf 10403086356) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925315) (lf 8707538819708075819020) (lf 1925315) (lf 1925315)) (node (lf 3424585) (lf 8707800059272789360708) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 9003083079038570184784) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 7084261378811794538524) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 16845553686) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 8707745985290935238668) (lf 16443613413) (lf 16443613413))) (node (node (lf 9739988966106397196292) (lf 900803493190197272) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055082509) (lf 810742496027377708) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 1130534359360454692) (lf 1663051) (lf 1663051)) (node (lf 8657952877) (lf 10066788374) (lf 8657952877) (lf 8657952877))) (node (node (lf 44533509398537) (lf 954863182198366262) (lf 44533509398537) (lf 44533509398537)) (node (lf 105564995961004) (lf 105565330604086) (lf 105564995961004) (lf 105564995961004)) (node (lf 121510330671253) (lf 1107993270875504708) (lf 121510330671253) (lf 121510330671253)) (node (lf 1720445434319454302) (lf 16375513144) (lf 1720445434319454302) (lf 1720445434319454302))) (node (node (lf 118209782145171) (lf 94563100622864) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056381) (lf 1130494775330652172) (lf 2056381) (lf 2056381)) (node (lf 6241755165) (lf 8707538817509052563464) (lf 6241755165) (lf 6241755165)) (node (lf 3162407) (lf 1107982273275691056) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3375473) (lf 1089541) (lf 1089541)) (node (lf 15369281669) (lf 8264925057125391384604) (lf 15369281669) (lf 15369281669)) (node (lf 1630279) (lf 1071941933532561430) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 129751902421006) (lf 7986798631) (lf 7986798631))) (node (node (lf 9597722763) (lf 10940022812) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884133) (lf 954857684640301100) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040730827) (lf 1044926383417786406) (lf 16040730827) (lf 16040730827)) (node (lf 13577380159482652917808) (lf 9445525681745670045718) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 29139004497941) (lf 13423370312) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325255864341) (lf 123158187999296) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116164759) (lf 1153030364848504859) (lf 135804116164759) (lf 135804116164759)) (node (lf 3227907) (lf 140750776959046) (lf 3227907) (lf 3227907))) (node (node (lf 1677910025) (lf 963870381587218448) (lf 1677910025) (lf 1677910025)) (node (lf 4094074925) (lf 1130538755796418572) (lf 4094074925) (lf 4094074925)) (node (lf 1826975) (lf 9445471630853560107016) (lf 1826975) (lf 1826975)) (node (lf 3424567) (lf 8560226095687728234544) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 15503515783) (lf 954848888547278876) (lf 15503515783) (lf 15503515783)) (node (lf 5436416071) (lf 13288128539) (lf 5436416071) (lf 5436416071)) (node (lf 1908967) (lf 96766955749396) (lf 1908967) (lf 1908967))) (node (node (lf 95118293049477) (lf 864785697394393132) (lf 95118293049477) (lf 95118293049477)) (node (lf 91276186993368266130636814) (lf 100067235512366) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1712209) (lf 1044931880975925296) (lf 1712209) (lf 1712209)) (node (lf 13724904574675183108148) (lf 114360215797796) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117108257235077) (lf 702645106632753168) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 10402988040) (lf 1499191) (lf 1499191)) (node (lf 6510256153) (lf 1099005862830047336) (lf 6510256153) (lf 6510256153)) (node (lf 3244301) (lf 135256305746036) (lf 3244301) (lf 3244301))) (node (node (lf 1302683) (lf 7084252369413516525592) (lf 1302683) (lf 1302683)) (node (lf 516151) (lf 891797947900542990) (lf 516151) (lf 516151)) (node (lf 843843) (lf 8707800026287440527368) (lf 843843) (lf 843843)) (node (lf 3178821) (lf 1153029265336860728) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9597689991) (lf 95668450738192) (lf 9597689991) (lf 9597689991)) (node (lf 1044931881714614408) (lf 100066161770526) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 99135754491495030974873608) (lf 17181139072) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7315497005) (lf 7305703368091958116372) (lf 7315497005) (lf 7315497005))) (node (node (lf 10671480971) (lf 11677491246) (lf 10671480971) (lf 10671480971)) (node (lf 8781505959233624260750) (lf 8265006135112823734324) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309199059) (lf 138004682096696) (lf 16309199059) (lf 16309199059)) (node (lf 16577781975) (lf 11811618864) (lf 16577781975) (lf 16577781975))) (node (node (lf 47832447000599) (lf 1008892084880637968) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953558581) (lf 1062934733338279944) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 6124949611188743929864) (lf 1827027) (lf 1827027)) (node (lf 3440925) (lf 9076590809066900946982) (lf 3440925) (lf 3440925))) (node (node (lf 10551816850382935736334) (lf 8264952076524132401176) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11806492703664705601584) (lf 1130494775867523092) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 8929278100447367282850) (lf 9395699724) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440973) (lf 9445669822222513602628) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 1335429) (lf 1335429)) (node (lf 29140078338053) (lf 6420241642551826022428) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926681115943860034904130) (lf 1130494776001740822) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443547813) (lf 8707908114877520871436) (lf 16443547813) (lf 16443547813))) (node (node (lf 9740205143287027277830) (lf 963853888912908312) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 90671650296583557193433100) (lf 7379517379178834346028) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1663115) (lf 1130538757407031332) (lf 1663115) (lf 1663115)) (node (lf 7449944145) (lf 127553416003606) (lf 7449944145) (lf 7449944145))) (node (node (lf 10035389090457605750792) (lf 900827140743299136) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12148170899) (lf 116560447045686) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653364884) (lf 936857584546742342) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1720439936224313406) (lf 114362363281476) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 118209782145159) (lf 864786790262095888) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056383) (lf 882790748511567884) (lf 2056383) (lf 2056383)) (node (lf 123160135106716) (lf 96766150443016) (lf 123160135106716) (lf 123160135106716)) (node (lf 3309863) (lf 8560172052492199690288) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 8264952078723155656732) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 1153006726825377814) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 140747018862606) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 810737553727979550) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707655931444491223180) (lf 116559775957036) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027382927) (lf 1071947981182058534) (lf 14027382927) (lf 14027382927)) (node (lf 16577896691) (lf 1153003976569323542) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801187861) (lf 622659) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025198314593337364) (lf 123158724870216) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 999917328870719638) (lf 1130531063778312272) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3326211) (lf 134154378182736) (lf 3326211) (lf 3326211))) (node (node (lf 3825410069) (lf 954868679756480528) (lf 3825410069) (lf 3825410069)) (node (lf 12953559213) (lf 1130485979371716622) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490641) (lf 936823494652919816) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359035) (lf 8707908134668730171440) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221798021) (lf 3441023) (lf 13221798021) (lf 13221798021)) (node (lf 11879637157) (lf 117658213859356) (lf 11879637157) (lf 11879637157)) (node (lf 4899528713) (lf 16846028880) (lf 4899528713) (lf 4899528713)) (node (lf 7449976939) (lf 114359142055956) (lf 7449976939) (lf 7449976939))) (node (node (lf 94568470126730) (lf 11544059948) (lf 94568470126730) (lf 94568470126730)) (node (lf 91277957943850287122137102) (lf 8265006131814288850990) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6510223437) (lf 1071953478740197424) (lf 6510223437) (lf 6510223437)) (node (lf 16443547861) (lf 134151425392676) (lf 16443547861) (lf 16443547861))) (node (node (lf 117110136348821) (lf 810731499300257808) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424633258007) (lf 1130494775062216712) (lf 65424633258007) (lf 65424633258007)) (node (lf 1549285556453179416) (lf 1071986464089030764) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3375377) (lf 9445525689442251440164) (lf 3375377) (lf 3375377))) (node (node (lf 10478020865789331144716) (lf 7084261376612771282968) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953575607) (lf 1130531059349127182) (lf 12953575607) (lf 12953575607)) (node (lf 1990885) (lf 9003074032256896827400) (lf 1990885) (lf 1990885)) (node (lf 3342661) (lf 1153035862406725688) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10134610055) (lf 107215269134352) (lf 10134610055) (lf 10134610055)) (node (lf 1400875) (lf 105563719991326) (lf 1400875) (lf 1400875)) (node (lf 128107132035271) (lf 792723704772952100) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906717868) (lf 936830091722686484) (lf 15906717868) (lf 15906717868))) (node (node (lf 11745222791) (lf 900818892459933748) (lf 11745222791) (lf 11745222791)) (node (lf 3288719405) (lf 109963242962996) (lf 3288719405) (lf 3288719405)) (node (lf 16309182611) (lf 891820488761327684) (lf 16309182611) (lf 16309182611)) (node (lf 17249001717) (lf 127555160834096) (lf 17249001717) (lf 17249001717))) (node (node (lf 84023517546404981246148614) (lf 810734797835190288) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1405154423445291032) (lf 1098963530357309448) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1728715) (lf 7674476113383164837896) (lf 1728715) (lf 1728715)) (node (lf 3359007) (lf 7305793449980110340134) (lf 3359007) (lf 3359007))) (node (node (lf 105014031999119) (lf 864774696439644184) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115624304816) (lf 882790749048438804) (lf 106115624304816) (lf 106115624304816)) (node (lf 7047258181) (lf 127552744914956) (lf 7047258181) (lf 7047258181)) (node (lf 3408215) (lf 9445795923012080205892) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335431) (lf 3342691) (lf 1335431) (lf 1335431)) (node (lf 10773348923200854310916) (lf 7379472334386467536924) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111478853765) (lf 882790749182656534) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 90169483231246) (lf 7449944167) (lf 7449944167))) (node (node (lf 13490004103) (lf 878288799225069596) (lf 13490004103) (lf 13490004103)) (node (lf 90673421238059478307602444) (lf 100067101294636) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928820162573) (lf 1130500274633703462) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315726417) (lf 140747555733526) (lf 7315726417) (lf 7315726417))) (node (node (lf 12013707411) (lf 12886237248) (lf 12013707411) (lf 12013707411)) (node (lf 16308920467) (lf 900825483691229248) (lf 16308920467) (lf 16308920467)) (node (lf 1761367) (lf 1062958374113345606) (lf 1761367) (lf 1761367)) (node (lf 8657838145) (lf 134153572876356) (lf 8657838145) (lf 8657838145))) (node (node (lf 7896026202252887867526) (lf 963865983540641808) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1400987) (lf 1044920335097200652) (lf 1400987) (lf 1400987)) (node (lf 778327) (lf 114358336749576) (lf 778327) (lf 778327)) (node (lf 3457325) (lf 9076680886557006659632) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483200005) (lf 3162487) (lf 2483200005) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 100066027552796) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15503909063) (lf 11141341222) (lf 15503909063) (lf 15503909063)) (node (lf 16040911015) (lf 9445615749340171108366) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740957921293) (lf 954849988058832926) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 7822230230848925761582) (lf 1433647) (lf 1433647)) (node (lf 14966907023) (lf 1153012774474874918) (lf 14966907023) (lf 14966907023)) (node (lf 16577880243) (lf 8707908120375079010326) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516071190675) (lf 14227767363) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702859460757) (lf 117661971955796) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798001593970114710) (lf 1130534362313244752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3514795) (lf 130857453863016) (lf 3514795) (lf 3514795))) (node (node (lf 84122707067016) (lf 13422362640) (lf 84122707067016) (lf 84122707067016)) (node (lf 12684992669) (lf 1130493675953225742) (lf 12684992669) (lf 12684992669)) (node (lf 140752589668572) (lf 8560172030501967134728) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522875) (lf 9445831940813982957616) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617319431) (lf 89620398407696) (lf 2617319431) (lf 2617319431)) (node (lf 15637815463) (lf 774706002426953758) (lf 15637815463) (lf 15637815463)) (node (lf 44535120437257) (lf 16846258284) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 134150351650836) (lf 15906726059) (lf 15906726059))) (node (node (lf 17043571204107) (lf 819750800632234030) (lf 17043571204107) (lf 17043571204107)) (node (lf 131404458762415) (lf 1008901980485681198) (lf 131404458762415) (lf 131404458762415)) (node (lf 53331750363153) (lf 107762541953080) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023543) (lf 11140530214) (lf 2023543) (lf 2023543))) (node (node (lf 7822230218758660702340) (lf 711654505045000208) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135801968418967) (lf 882790748243132424) (lf 135801968418967) (lf 135801968418967)) (node (lf 778315) (lf 1130537662861443182) (lf 778315) (lf 778315)) (node (lf 3522833) (lf 9445615761434799013924) (lf 3522833) (lf 3522833))) (node (node (lf 103914386137229) (lf 8264916047727113371672) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292319) (lf 1130534357884059662) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 81373255860236) (lf 1990887) (lf 1990887)) (node (lf 3260743) (lf 8707755023276515573828) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355901063) (lf 1335312) (lf 13355901063) (lf 13355901063)) (node (lf 11611234443) (lf 10603823134) (lf 11611234443) (lf 11611234443)) (node (lf 114912455598217) (lf 882795697320525860) (lf 114912455598217) (lf 114912455598217)) (node (lf 909419) (lf 8560172037099036901396) (lf 909419) (lf 909419))) (node (node (lf 26939175854093) (lf 954862082686738484) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416605713) (lf 8265096207105371308084) (lf 35737416605713) (lf 35737416605713)) (node (lf 5704818709) (lf 1044942876092203076) (lf 5704818709) (lf 5704818709)) (node (lf 140753999134952) (lf 135251742343216) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 87421443301511) (lf 86866519113744) (lf 87421443301511) (lf 87421443301511)) (node (lf 499755) (lf 698136016963354636) (lf 499755) (lf 499755)) (node (lf 1663131) (lf 78074452492296) (lf 1663131) (lf 1663131)) (node (lf 3490079) (lf 9445624769733565399078) (lf 3490079) (lf 3490079))) (node (node (lf 999903581552459926) (lf 109961363914776) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441922736) (lf 936833944576983060) (lf 140750441922736) (lf 140750441922736)) (node (lf 7315693605) (lf 140746884644876) (lf 7315693605) (lf 7315693605)) (node (lf 3277145) (lf 9445669823322025230406) (lf 3277145) (lf 3277145)))))))
set_option maxRecDepth 524288 in
private def p33727 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x90288ac3d907ed444e3a187298e521f6421a5111803e17ba887c631086b101421a42df85be1a2a886c40500da10da367c6cf22171e2441ec82d1079442618a83a4a20f0e341cf82b2a20b083c31f85eea2070904880d0530e8543fe0378e94a1fb024c3c2c78521f721343a250f9a0a6208287bc10d1bf543d6202843521e7024c878c7d910961d0a877ccf1065630223fac8490fe91af62f787090d7a1602876c3ad07d910662018418a1d7101421850e98f06439e42587d8a1cb081410f50e380e202a286dc70921b5438620185f708ba106286fc74f0f0d43762d385bca1b71ae42c050d7865617e401f8220a19317dc230864aa13b081c0348351047e41661bb878f10961ec274ac27d016603ea717ce2f021a03fc7154e2f9bb6041c6fa40db823a056a06bc0d70026036a412c3df20b115760e583cd02d607c2255c5b507de204c40a87c883ff073c0ff44a784fa0c241754401894e157425541638e3a2cba0aec15d002a058a1ffc401070e0ffa40cc055084d1cb627a84b70a6d1cae007872d0e551ed605880d48ed316d438a8733a06e2032296c30920f50b6e42487688113182c212400780ba017c030805b0112021c08488190a5a38a47498ef31dc60b6c399861d000d1e362fc821e800f097c79380070002095c766878d1e091cce02c825f1e4e083c003800104aa3c1412b83611d9a3cb42fc86210e6514b6085805d00b614b474a84b71c3514b6085806100b614b43da8e2b213a3cd23dac52d00b612dc25a8e308a5b2064084810b010e022402f805b000e00042968ef51c563b9416d825f1e62095c30f8f071d9e1e362fc87338c96208c412872d0e661e143da821f06f20a2c1f2830e8a5b017c02d90c90a5a38bc12f84b71c5914b68648819010e022402f805b21b638bc30f8649081a0164322909706c212dc5dd8bb91c4a38d43c68443095a12cc28f852d21ae160286dd0c91032021c044805f00b638bc16d8bb91776191430f8649081a0164712878d088612b4259851f0a6614b42c08e3521af435c1bc83e50e0a16e4392478d88e2389c3c682571c3d43661b38539062a13b40b0450d8a0e14342c050d78f621ed43948733107e2094859c6e90b92192a004c009000242ca86ac31d0749434e20684770c6e110a868c31506c9433e02a815ea19b42dc3d950cb909620823ffc7330ffe155a856c11d033d3a2e41687b49033042402e805f00b601641a790ad1032386c7458e8d05b6425a856c34f0212022402f806100b6016400380011c523bcc77182db041e09542e985dd0c3a18e412b8f271d9a17e432588230e5a1e1410f828b052a19d479448198216017c02d88191dca38be25b8e2090330d3c084810b00b6016484b88191dea0b6c715481980b20d3c84b8645081a0424085808900be018402d90cb215a11c42218533213612dc25a8e3504be0c1c7188e2d103238bc308867aa1970d3c02c90970112016c86482dd05b6097c12b8e311c5a1e3470f50c98212042c030805b2135431e205842ca18b102c10680570059430e308842ca17b42f432550c1895a12cc2968580a17f2f7c5ee8580a17b42dc41150bb8c32015c21448198c4e002400385f30cae192c410872910321b8c2e847d590161f5285cc7fd216f21343c250b589fe27f2849c0530682057a3c6c61f0bee001c00090930c96030c414821f0e731ce43c640b783a602da859c5f70c96421420d50b1905a1ffa851c22700591e0625b84b505d51d063c085b50e82205a3bbd0a30eed42be33e82eaa15b389c77882db1dc142ae1078254a15304740cc50298b2640a2853c27d060e0baa852c3bf03cd428e429880ca14305540a2802ca13f05040a7802c83cf16540f3509d89761304792509b9dea388c25b8ef2a13316bc0e780f90401425e107864504a942561db83fa8fa71f4c3a7c8430e9d424e30f9086a11b07348464761905a1d82848c84d0fa1423e3b6880e8ff7213c3ce47f9902a1fea39dc73b0ff142361dc81e8a1170c2c1fc50898faa202c3c547ab8f5621243b75087801200042fb84190c9642163e8884d1045420e18282fb1331420632d8672a0ff0c2c1fb4835906a1ab283ec27d05cd2146357883590a2214c417473d8e7a20d283dc3b707ed41e61b6907787320bba83ac21104260e92839c27d057141c60c481bea0bb0f0c82e506f8e7a1d6c08a506d8f8a1db6427876c8ebb1f2408a873f8e7e1d72835c22507760aca834c7c50f53213c3d45067860a0fba832c31520c709f41dd83a4a0c30ef40a483f2a0bf07a40f283bd02bd4176189835ca0b705440e35059839e06040ff50578c2a10aa82ac78320a7212c3c7505190ba0fac3e5c7410f95413e39488190ba141268248714a09b026c825c1850389412642c87a5906e1e923d1c8530f45411e08e802ca08b073c100504389da145a820c22b04e140fe0e58305078e0fbc0f9903d8f8640ee4298776a073216c3bfc8150efd40de4298850a06b0fdc819c38906c940c61da83f6a05f0eec15a502d87de40ae42888530f8540a61df81e8a04f0f141d681c905e60fbc05f87c903ba1cfc3b95025839202fc0ee9023822a40863b6884f0eb1079e0e6814b03cd0fce0e681e687e30fcc1be83f0a03f07242c483ad03b540760e5859d078e07c280dc0a7038d40661b983c307e1405e332839f0b01) (ReplayFast.packedGroup 6 0x1c9a35ac8390d69196641586588ba3207c2e84805903a17422b1c8090ac5200e4028562900320042b147bb900e158a3dcc8030ac50e163dd83848e631ee41c2400f8e62003a397c72f001d1c9e393800e8e6b1cd400747378e6e003a8e9c1cd23a546ee03391baa45b164c89051a580da46921b5c40d06d546de22b91b684ab083c12a5159841a456210fc5ff043d443e036910e9033102c40c452d87b214b2861c40b218502262058088a0530734814412783a2049a361c7090d850a26108828883c707340f141e5839a07920f5c1cd03d508de1068236884f102c21346658e161992221c40d08850c86109832089f3104427c41fd839e07f2101c1cf040507ee0e781fa8853102c21444258816109241dc6411075425e0409096a177102c85d518f87320e4c1b244318c4610148c78430a45713b429a522982f200b2908c461242109063128207241a0902913c33b07490af624b8580856f0adc1c582bca44b15a42645223825207028c2c461230948863798538a43f02b4074521d8082461290dc1590046034290cc621241a460290bc565219715a4262478f8c461e3c865915aa0cb18448e247bd87ba41923b9c773070a20543de52158646057a3ccc7c10f311f662b385348f1f081c202878f0fb2090421b834f0a3e067a909c6232289484602090c9210a46123b4c59b0ed1483e04c920da1f2192a905c5f70c46451a904c5770a7d481e2d58538a30b100c2fb9184a40b083c1385203a0da0fa28fac40523e9143e09085808a13143c28448478c42211a900c207059a08fa20dc403083547fe1038240a397081c31291caa343081c8dd82cd234147f63119112a3f703f4049513580fa083c1b09134a167188c21a48479052211c85951f9806606d404a51f781e200b28fac523086d462e103918aa3e718948d151f1816216028f7c5f522b547b632e8580a3d7196c33851e9a1f602528f3c11b035605da8ded101011d14c629891bca3af12fc2c0483b881a01fc29984428d93213441d86c89083211441687950131206e02a84288ecf017c8eb44cb87ce0de2006c6270cae1ba44208847109a1f0440d87670ba200340bb44c7898e15c426551e586a6416404c475190961d423dbc8530f6e0e128f1c6530bdd478608d81ab09fe010409d51a3840e468a8cbc523232d477e3039080886710142195197880a18c48cb91dd86a246928edc0470151476632a80a8a33b01b48ce91a4a3af18bc04c86b3236b1ba48da87988a3b1bcc1b445198a32159c28e519f80da467a8ced19d0f314756379853a8857102c2155197a32e10da3eec0e90ea61f728e9c59503c947462bb85710a69473e1c582e4a39b0f5c1b1838907ed1d8e42587628b97172c2e391cb86a209028e4c4c5238f15dc29a51c588160144214519fa336465c04c47d180c2467c04a4099840e02622acc7d109fe21343fe8558a38717842f1802ca38310141ac8527234a465e8cb87e0a37f1034303805108e610a28dec52b0b0146ee3148434a37306240e251b780c2466a8dac7c1108d46ce426881b0ba120fe425883e8007000c0bb5117840e017c04cc62f222d025e04b8001013146c62018037083546be31890f4a35b1db43bc51ab850a0e9287dd0fb0fa146a601b853ca34f081c31783590481469610386310481440e10381ad06a2440c04b51a3858608fa8d0c7e1232e08fa8cfc74b233b1f043f1910ea33710143168521086d466602a81c28ecb209c32542a7a0b21d92150c2a705420e928cbc80b0f2d46562f2868aa3270aac06a51918be6192a8c7c64b231b439c410518b858a08fa29ec4030c0213f420d453b8a7615bc29e518989da14e28c3c6b70c2a17ba8c2c4ff0835415e2059056a30701740bb8003012946061ac87648a4f18b42938436a2ff456c030882722fb02543a4c80b0e910dae320807508850da61b4839106d545ee022913aa1af081486b4765840e1d928bcc19f002a02a2421c7930ea7210c3a95177802a00440cc51758022066a8b9c207047e440404a47658c4a01a4120434d905a1d921a4c34d07120d228b8c1cb0b360f54389903903e145be2d584390a6945b62c8916b8b4a16f28b4c1830b5a14e28b3c14b0b2a145a8b2c5a70b81458e578916187520eac54a41a1837206d4728419d834200740ce515fa2be39440d88e44a2bf06dc0d58e8e8cf704740ac46778b2216f22eac67b0baa19da3cfc8370f3d457626584c3016a03ea3d0c7cd0f41456e311864aa2b3186411b515786c209b2284c5090b01455632d868aa2a702bc0684201871a0e1c2d48200a2a303bc016425587be0f8412a514f87ba0d8a8a6c5d30baa1a2a89cc7230b85412682482d48f3b44e43ce514b8c2242028a4c62500da451e32591458e52208210fc20500760a5410f5143823a057a8a0c157068d44fe05780faa27b16ac2c0513b815e035289cc84f10a944a60a29128a26f083c89ac64304a9129e1ec84a68b8b15942e251338b4e16f42e2c569098510b620585910859170e2e285650b8544c642e87bf870a1f343df512f8b5a14d2896c35d2257215c3d7c8490f5d44a62ca83f2a24f0ad415e827f01a54496345909987c242624f6c50113d907a60e681e8a2470f6434551218b5216f288fc0af01a544760e981cd01a5446e426883aa233084413f802ca1eb018487a511786a6)) (q (ReplayFast.packedGroup 6 0xd1a9aec22506890ff61db830907f94d6e2768536a6b310fc2f7535782a20d1a9aac07900594d4e3428834a6a313e40f053258bae4c929a7c593269b1c8c9a5c5a70b7d20d641a8714a6931fb425453478b52209299cc6e706264ce29a2c3d50e2640e40f95343825e076a9a0c39905694cfe2768512a67b0e4c15a533b82ae0fca3fcc7f90e2d1eee3dd885aa67344c438b43fd87b20ff299bc6e70e254cd6391932ea6670c4c3db53318b4a16fa996d32d09494cbe2c885bea65b1fc43b847f98ff2216a995c2b326530a04338532780aa48ba992c5e50ce14c8e1eb9030a643059436f8366a63f0914172531d8b264232752c59303d136c61eb83fa9b171d6c3be4d899d4a362c036806b1b11362e7528db100d2362a752c05d00be018475250f180be115c318809521e210da98dc6052565490623d9240a6334b1419692bea62f016c081808ea62b06cc9588785012d4c4e02192c5211214f20f0c04d02c207340f08580a623182c40d504780ee411a987c10f012d4c36318823ea6174acc08490fca6131d2404b5307823e0c82331c66307494a0603c92808f4b17e401a87450e8642dc829878d044248dc1d782790f494c1601a810921fa4b82981c5ad03fd4c060dc8007812a001c04b47a58c4a017c91b91ff06260f2c1c2c2d50f4a0e1297fc037037247a68f4853ca30b00cc8fc90fb230920a62818828a5fb00dc42752fb8c4a192a97cc62521914bde056823b25eb039c395c1710e554bce019846325314bc63e183eea5df0cac10d52ed8f0a088290ac60524294bae2d690448d771aec19052e987ce0dea973c7471d160dda972c749011d4b8e0288426a5c317e495952df8c32015c86352dd806243d2331c66305114b6e01b8094a5b3048427c51fb8062016c8fd47618ec208823b2c7490ec94b5e23891c4834f069c04a52d58c0a4a62969c60525a34394145913aa59f182c23e91c4a0af015482b48038fe2200a966c60325654b2e30592b6a3af12f48eb518b8c56462a964c62b10394b1619692c4a58f181420c52b98c5600c407e92b8a58b180c110523b8c0a48ea961c31506cd4b0611092bfa19a0dda3b0c76102754a5627f9294a57b18ac11f52bb8c56017c08292b9859a024c880823ea56f11cc21452b580ca4aaa959c03b051e4392958c041255f0cac11052ad80d20d448ff52ab815a03fc421514780da18942fb844b228d4a7e021844b253e0882954d28b10454a9e18a83dd06cd4a962b28538a54705f409352a1a34643e4864529fa16e208c8ad529d8bf210c289ec4ed2279481e2769206a53715bc2de47398086181494c832b0fae1ce4110529989fe106a94bc049056d4a5630290e52112106a4bec9bd12b205b44be5293876e0fdc948c39305711ffe8fa85230ffe1f7a947c625217b435c2fc90bca3c30104201811b22fe4782946c5ab0a694a2e85b8220a51316bc0ff47618ec21e22943c35124a54a163129256a42b010c20d822109f64852941c05f23f14a06171927f8c7e42aa93ec3df06cd49ee0d88378a4cb499487551f580d647d293cc3d707f11f7603391bb058e1f7293bc315068549d614285eea4e715d42bf84c4a4e3181c8f5526f8a22431a936c5dd0ce149ae36d85128fa717f4056803d0526032c3e98418a4d3144c0af526787b645ca870c49b21c1499685887dea4c7485c8b251cb80d2472a930c2ab0ba915662ac87cca43317dc90c525f8b22145292ec5b10e49496e4109259a1ce443a92bc5f70c95495632d8814a4a717dc12052518bea192a91ac03d246920a6300841a8eab1d54414472f8e5e03a2927c04b249b182c21448438586210a925c3db03f5492618b81268e5f1d4c39752478ae216f2922c429084e185428b52438b5207f2744cecd0a463a2282bc51120ad490603a905ca47f320c6428580a0f30f7483c523d8b5e07f291dc49d083148e60389178a3e701948f952378c4a08fa819d03307f148d624e90e0a4671c1c35b8704a463019c8cb47998f32443a917c6110851487608e9178a41f15bc2bb84c4a3df0f741b251e58e460ffa8eec5a9208947062c981e4908703a4421823ea34315bc28b5197a21e18c416187998fc61e6411f5187a1ba169c912517f8ec2003a8bcc19b033e0f7c8b9c5af2089432e37e83fea0bf1914221505d8c6e110a812d0dd0b4e432a40dc40b1035405e03b917890a7017c8b9484f88b245fa426c1cd20bd212e1d990249093189490748458c52468241cc05f23c920de0369196905b1c2c80b482b88aa47ba40fc05b23e51d9e1a98766903b017c8d145cb80d2172a40ac40b230d204e03691c08a4f1014293480b80da47723c6c2050f19076e0e481da83df072c0f741f3839607ca10ec2050439088e10282228437081410d4221840a08820eec1c903b9075e0e481d683b307240ec44178806105a20ec403083920261b7905c83eb072c0fa41f1839607c2121c207048508ee103823a886f101421b423f840e08fa11ec20704791f36230921c8eeb1f343ba475f8f9a1d7a3ddc8150f751f0640a88128e6f1f0439b47558f821d523a5c7c10e951cd640587348fc3202c3f047f1906e1fc23f4c8370fd11d6e41b875a8fcf21243f347b9909e1ee2398c84f0e611fb642787ec8cb3214c32c480190a620023d6c8530f59201e41688448e9b21343a647279096) (ReplayFast.packedGroup 6 0x4acc3c5874911421ca401784b515224c2c8fd806109762f3a548c8a308ae0e34149839f0572349c10a838d0ada0e6c2bd846319ee01541a58bfb0a2e0cc42808a90914717fc959878b0e921e1c3a78109052600bc45180cb000a02b4985808f08ae06e467184c1178d2fae22b84691a2d228e2ff802f071a0e7c15c849f114601545f5844508fa11cc98580611a2d2fae14988c891a72f442608d169193022437e86db152a23243518cf491931a8c1958c0c9147128437e86a31a25132e08482930e5200bc1c6839f057207440e984cb11464314029822b1192234c2508cdf19462fdc0d9805f011e1d0c82980990df2343a469c1cd14422a3c2b6857b11a604dc28a8aae91a72fdc32a84631555232655984a119be342c5fb832f1529228e042826a8e9b106487d8092899732cc450810905261ca401780190ada15ec12d88c9177a304426580ad11461d143a680cb094231fc02a860b08fa022488286d30a2d232625d86a51d9d132e65988a10c661ca41c6839f05722ef405684cb0d0e42aa451c02f1145132e0848293005e0d3c46487450e8e1d3474580cb094231fc02a8beb11a60ddc265832f19321bf46484cb384b631ea3e9c4a10fa530461c6839f05723b3c24f898e8a07140c1988a9097472e8c02b804b16a52e8e5af804918fd27760d98cde91d712dc69e48d3836631ea464c02f26020424468802f0afe15d42b6857b088a06e498b808f177a018402e923f182212dc82f81891d9e127c4ee48a580be462a451c1b9262d22863498c608e5307440e9872911460834450802d1192229414988d2914b0e7c0e683951746355c68f82e719660b1447580c71149347e12d86991a8d232662e838d073e0ae40e981d11146083401688a1042a1ca41ca93df05ce2322451c729071a0e7c15c81d1072a074c45188d11a3e0b9c10788db0059347e46888c9919232242bf81d10aea074c455820f005a10342664c8983a6073c07d48d38d262e9a468c8d127ba2e8a468c28f05263222455c8ab058e0b0c65b48ab8afe15d42b6857b17820b1485f48a3871a0e7c15c8cd311462e42394c38d073e0ae43948cd317222284451cc77052a07440e988d1093e12846658cc3081600b410785db085211fc23e826e91432e44669838d073e0ae40e881cd03a60834862802d1986128446988ab017e21ea394c38d073e0ae40e8839503a6228c450872905ca347c10690c5005a103469c8b8d16fe2e5c5cd8065232e112c2268b9f04ce2d1269cc29327ca232268fc395071a0e7c15c88a30e520b9445081d103a634e41498d1f119200b420593e591a212849f0cca305862f2a69ccb8d16fe2e2c16182911191347e1ca838d073e0ae4451872905ca17a42f1868a8e5322841c6839f0572228c26084bb03a2074c68f829311a22dbc24f840b218a32ac68b802d1d9e18c403685db043e10a43c184450e51347e25d86a51739340e880809297b30f1c1f648d183a2074c46888d300592dbe5b7849f09362e5a5b7cb9d094233ea450c38d073e0ae40e881d316de00b45d1820d19120a3c0e688a111a203044344b6f871a0e7c15c88a319662e8c205840d1a06347c01e863100da2dbc644828f0c0a234c872849d0f0634e482991a309762f625b7ccb3081a347c318840b1a0600f49f08d4704ce2dbc084844d21e94f86659840d1a3e01b4318840b1a06112c9f087e108694f86036863103a6073c3cb91f3047e2f6415f80fa914707440e9820f005a102c20693e11746340c68f803d1146322412c825b16de351c084846527c7188c87a48a3839a0a3c46988a3018221b29f0d3df0522236a9efc40b27be0a4c46984a118fe096c3508cfea7bf2e2c12d86a1173d23260e881d31192231c01653dd85222e2a9edc095262e01845bf84b717354f6606381dca7af10442068536a7ab18443078512a7a716b437981950a71198638586610b014f462ca80b5015e16041c781e8a79f06340c9802ca79b166c0e485890f714f2e2768514a7930d0417653c787be16b40ca81fea78b16249db53c387be06040fd53c18b5a060c0fe53bf8b5a060c0ff437f8b124edc84785b4853f15dc2b8853885370a7c1bf829aa77b40dc81d83d5271e07cc33e93bb81ba1332904c5ab241213329dcc4ed0b5610e48b7853722e31b7c0b29170a76f0ecc05f81dca75b0eac17993aca76b183c33993b38bca1b72176c617046d0ba6176839305d14ec62d5817d0a714ebe0a591d2a7170ef49c553ad84f20a729d5c24506d14ea60a58514a74f09149d2d18f05cd4e8e0c381c4a743164c830539f89ea049a9cec3d920fd4e6e3919330a7330f641dc93978e460fea0fac5a307aa1b9c0fa5395876a0fea9c9c83b20be0d929c8c685271f0f542d18714a71b125c05b538b8292078a9c4c4d7106946562ef9194a70f0bdc9a941f582e61c5c81c81f4a15f03748575383a7060b529c2c3d907f54e0e3bf87a6a7030ed46d8537f8b224cc29bec3b907f54dee13c82f705394de6128914ea6ef1cd4402537587921c4a9a4c3d707ed20c641a86ad0abe4d24418522382ca488a9b9c31526e308941a1536f8d0a1c529b6c315068d4dae308842aa2571b7c0b2836886bb0d748958712a6d3164c81483f3009a033409e802ca6cf185421453658b260fca278c4f1024d4d8e2c9934aa6c3026c0e2535f8292))) (q (q (ReplayFast.packedGroup 6 0x3b3a5cbccf5172d234e0c48c008fab0e7c1ca81d3039e1f5446982e701f526166958b8691a71f54469898498e715fc2ba856d0af62e6c147923e930b130462847d5871a0e7c67182b318aa1adc62180051966261445591df18e60a3c68792e10f161f5468f923527c1347e46b8d269a1f2f541618cae98e731cc1618bbc930b0e7c1c68ce3056600144c28cd38bb6347a4c2cc55188632cc0868395073e0b941c68ce305661adc0028d2719a6343c4c2828f18fe11746434d0f8afe15d46874d2783a2074c205804b0059334e62a8c43196604341cf88d3071a338c15986b703a207340e98cd31a8200b2687d1df099132ce1cf838d19c60acc62a8c43000a15fc2ba84c923be1aa45cf48d39a1e10bc1c6839f19c60acc62a86b71886001465988d31a4e34e46988451088e33fa698c10d039a34c46a0c0a512d726ec4b580c7131934c608681d103a634c269cc10d03a2074c0258d31805a34c414788689a631aa46434d2b851e30ea693c0050cb60e341cf8ce30566181c33a4cb3885e15fc2ba86a919662e7a68fc5e90cf1343e1c6839f19c60acc00285d90bce19d267ac28f18fd338e62a86b718862e1c0e981d1041a012401690c51896043424e887a99a710346284cbf885e234a3c3c78725dd32ce8ef84c2992b118c2348cfa98230acc2ea4c0d8372337a600c6f306cd2fee19589ea97c3024c880918a97631a7467d4b6b80be46f48c546b78d6e2dac62c4ba9971a32dc65387dd17812dae0e981d1071a0e7c5b582b3041a00143038227005a179c3384ba3806200dc5cb4b8b97160bec17b898a9717261418089969703349c6ae91bb17c12dde31490f496e72e4c6718cdf18f60184302930a96df2eb4687931b19292dae2ea80049087019442140cba1be032a5b3c03500622e2a5b1c05327912d7e03090f3236d2d4e32a892e943f118c22b8cf68d6f00141cf81d1071a074c35b8a1f16a62d7c86282b322952d7e25a8b5f08ca11645a54b5f96c6112c5af4b53800a287c32d86b7073e07441c681d316a618448628b59856619e25a9cb5308ca11ac67d4b5396ce11745af4b458d32348a50fc6b7188611b434c8b7291a715fc2ba84c28fbb02b407f87dc8d6f310c0e881d30d6e287c5a28b5f218a2d4c9708699216e2dcc41181d303a243145a985f922b6234a50fca1f18952d2e25a8cf6943f310c002839f03a20e340e681d3218a0acc50f8b8b0bf200d45ac8823104e42dc3a4822116960c8c0d281af036a2e145c080550cf52d660e981d1218a2e2c2fc869922b61aa45d38b9b096a2e7250fc611143e074c0e890c50c221a648408c8c96974f6c5a54a1fa5c24c1434c878b00c21d243548675143e196c6914b4b812e001c0878b9c8d6f310c35b8004968f018421b46b78d6e311a50fca1f173a34f48fd84c117a1287e25a84b7174e47ec5ee46b78bee07440e686b70c9648444118827212242dc3a48b47168a2d2c01e931b083614f45a984fb16ee014c1a081608d6f187c31186b70e8a287c5a388d396c61aa446946b7a1221ada5a3c0370372025c003810f27b62e7250fcb73174e00dc98046b78c4a188c310861f0d521a9c50f86b716e62d8c469c4b516cd1ade8d488d30d6e357425a8d408d6f183c35b91eb1ac11ade30786b70dee359465f8a918cb64412469cd2b11a634c250fc40d16c634ac69891a911a71bdc69348d1841a083c13648c98816103424448a18c42192a3ebc0610fa706e404a474f865a0d4c479472983a2074c8e1451b8bba19e2002c729000a334c5c8851b198601545f8804b16b2015c63b802f036a1d3c22b8469198e332c25b8bc500b603f410f87878f0a023a3a7c04b16b201545f881b500ae31dc01784cb8996087a28dc0051722334c394802f0bfa146c14a8c770092014c5ac8bf108c606d497987d70e96001a28dc0051722334c250838d073e0ae45594503821a12744c740bd931a287c0608aaa800b3174394838d073e0ae445080050a0602942bd856d0096011c28a80bd0526146c2508aab155e13fc3c3845b17f612d45ff451b8096312a281c38d073e0ae43948005017a0a4c281851b09422e8c5af80550e9e15b42bd80891192145a3c3c4491555140e3948005071a0e7c15c80bd0a061e1c250851a8f0f2d7c23e874f8d422daa28dc729114200141c6839f057202f4281829309762d1c07f898e8a070a4c1c6839f05722d9c24f810d131d04ae628844b18b103264c7810d18a902f65a2804b0092011c46886a1173e02f437e86a3176102f65c08b8b172e0e342b6839b0af62ea41a5851b0a0500165c388a10e52001405e88d301921a8425d8bd4819301842028109052600bc05686a10fa633fc02b8055190e3004102821f0f061e1c3c587270e9e1d24064812b011d1f4e084844d0fa5234e25a86a11a35228e2508465083121ae23584c11a35132e3c58749000d02f6002810905260e341cf82b9131e127c3508d34800b042414988a10e5200bc1c6839f057207341cd84cb042a08142ff92b30f061e2c3a488a31522001420280612616023c226845319f6350402a834b17fe0cc450c8a8f017a04ac39340058bfe4acc3c587490f0e1d3c3c1820502120a4c017838d073e0ae4002808f005e07344c7896110d6127c5b780bd00aa1c9c0958bfe800b001402d80cb093e234a548c4cb0bfe) (ReplayFast.packedGroup 6 0x207a3e6c7cd0106021488e804f04dd2f860818092979f1d0c82992371ac123ae06e88ea8f9b2d1443687cd18862f3c08188eb8d3223aa5e7c4c1096a332c5c8c10317a11f36041886d081a2ec40268b450f9a2fc45ff8699096a30123e6cb910e8a42443e64b9f896a332a5c8c1b5012d23ae2bf85750ada15ec47590be968b1aa4621486d810621b45a2802f22392d1688e8b45009e00441458b91216e1e3461d4b9197221f6c8598c509723074c0e7806100be016c6538bcf05c603ea5a2c1cd01ad21b60418b45198e018488e802f0c4607340278c7701ae0a2c4364b45839a2d1403086230d32447406b802f009e0a2c646886d8f1a43a421a486b85160362127c2b101b1020e62e8005007a01645c8808300f201dc127886b10da2e7c5c68ca7182a00c4311809317bb1d0c5ead0e723e92e7e002808300f2093c62e8b9110d621b403b8059007a18945cf8031170a440c5c94b9f8c4a001402c803d01261d0c8299237173e0b1487a8cc6973f189401e90f51a4521b60028059007a333c5cf8caf1a9600c45f0486b90da21ac22b8d1a90d711645ea424f810612ec002808300f22e4401e824f10d6346c5cf8caf006246ba435cb910106093c62e865b007a21ac31190f517461844338486b9722331c3548d16849f21ac69a84591a2d020e5c8800500b200f462e824f0106346c6638bcf173602b45ea91fb0e86414c3a891f3194e03a415f82c71a4618fc8aa4bd5888a119485d8cf68107001402c803d0106116431192dd0c4611645bf91131ab910662fb84188107001402c803d199e2e7c5ea803108ae024c3a19053010630a403e8caf0fbb18c440e408398ba333c5ea8b9f000a115c3ee8d4b007a2e440428165010618fc5ee82bf22a92f7622b80590062024c3a18751243d093e5c8800500b200f462e8b6710da024c3a290b7049e2f72639c24705c92f7668d8cc718e61e34641424f807a2d9c62e8b9110da4f8c002808504de093c03e803d00b22d9c62e8b9110da024c3a190e70e8a42dc00f8ccf190e2e7c5ea8c2926364c2c3ee852719fe180c6a58d5324aa353a436d10710da115c68d846519ee452c5a24bbd977a46ec6464b91800a02140408b9104dd2f16238922e973b18ac8c5823f059a2f125c8c00500f6020402c8b9d096a355c5ee8cd7198632745e28ccf1722119495c4bdd9a4e35945ee869917a935966ae874320a6358440f92c91a9535866578699196d355e23890ba9a4f111485d846d184b118c67f4b9d800a00f46ab8b9d08da11a469a4b9d80f601fc0408059173a2e7c6148bd5195e343c6934b9d80b2020403f807b0d52039e5e88c25173a32ac6ae8031015a0b0c0734d5da3f62e1a6abc395000a01ec1cf808105ca317464e8bc5199e2e44665803108d64aec66b865b0c7a1a2a6a3ccab05862f425d4cba91939350615580d69a7306240e047d583a2074c3ea4d3183a2074c2f385e9005934ae87d91f88ec3180c19887609a4f00c48fd80ad01cf039c3a14cf5858606b41a89317220208ea671c269056932ce4c380c71349322682a90e49823113421a4bb183a2074c107808100591c9e302804321fa43922e7c1ad012d039e103875120a608fc11d80e70b9e05c43934b978586266a4c2c5a303e521ae229886a922f332c69e918b195521de81e83ec90db333c22c8cc690cb1f141f448618f3e1f1a09dd17f02751ade22b8836819306bc29190f0807b00146218b8701fe04245dc806f169d001600286b7007a03242418c43170e245c07f84bb1771001635b80c9014a310c1cf81d1071a074c002802d041a0acc4c28868800b00f435b80c908f2001428180a709061114621839f071a07344308865170e312c62c8c510bee21dc1598b97018e21b243bc38d072a096461f83f7188e01b443b837304812e5e61d8c4b16b3010c3028ce32635245e62c869918c10326002838d073e1adc0648049182103260e881d301921f562ec85db0059032600286b7073e07441c681d30faa00b42f380c904ce2d62064c1d303a21f5401685e7000a032433a48e987ce245a064cb8703a607443ea802d081a001435b803d0a06310c2bf839f071a15d41ca82b304b22e5c4748cf71946188c03680c90a06328c25d92ab17952e5e2068caf1a3618c40368b9709764aac5ea4b97881a15fc1cf8575072a0322474c40d073e0e545cb82e7191222ac474844b16892e5e206839f072a12ec1728b970896329c5e7862525692e5e1c6839511d20bec1fb89168fab00141cf838d041a17a45ac45038c22012c23f8428825704ac62540c985ce3224266403d8d6e1f54107803d173a00145d8865b18860e7c0e8838d03a609641598cb3019200b42ec867481933b3c673838d039a0e6c0238bff068603241958a190182261a01ec6b70faa083c6938c43073e07441c681cd0736074c5c3810d04c20964159803d081a00b402380a501420d0c4b5850308ba2e5c5fb896112a604bc4c3450399fe321c1478502807b1aa467f8c871a36127401e828f0c0a43942238ce3a11210625d8cc4319c62ec45cf8699174d2ec662186b70faa338c12c8d2b071a0e7c159857f0aea130c0868259041e349c0e881cd03a6103401680a512d62ec4281845d19e934ae69e86991a692ec65d88d069a3f10342614cf5851e321a671c6b704c21f52659cb9d051e)) (q (ReplayFast.packedGroup 6 0x2f1a5e5c3db277d2f1e2d18b9f03e21b7c0b285389783161c26b85b4977b163c9ec4bb58b1e480c9ec4bb18b5216fa5d6d0bb20ca0aca5d4c3f303d202bc8504ba782aa07aa5d1c31522812e7e1ea8712973b09148a74b9b8b3e4cda5cbc58d276d2e4e2d1903b206e07c41aa8712922f163c48b4b9187c203e41014b8d82ae1b6c28b4b85877e4da25c0c1f31b16045a5bfc4c90ad216ea09dc0ad007204ea5b9c5a102da07c2425c30310952dae2ce871b0b6a1da4406867d2076129c06e81f296cf1ccc3894b5f87ba4c7a5a5c3c90d0a0bec41a4b2983020f7c1b14aab87320e2411282b4943f0b9c17580af26a927761dd934126b926f626d8114933f01e489b48eb91d613224bec0550a124daa48bc0c103b923ae89f807b0985239e02782b1046d23963078a9091c700dc2fb884f0c4617dc8ad80371046208484890e7083615145a348ab84aa07fa35dc0350bf2213a08fc11f0d7521e602f923690db424485b921490d70154937484588f6493a40fc0430c0a106a3ccc071023a06f40cf474783a2074c40f4575866208821cfc35104810e3603b81a281cf292405f8aaa8107020c5a7874701ce04ae88e800481cf027c62e839f0aea0e542bd8799000a00f403a807300de01c4172853701ce21141c68ccf198e3064095852313790e363cc8005007a0e54039839f00de0b9442280e700ea15d42bd80710a6e31740e78d0f02560e3404d897c871b30541618bb4825704ac28184670719211603a85750af601c429b8999133e026c2a5895481cf1e64002807518ba23ac03a80e68f3344743a3c011008a0012395c06d0f3115fe0368844871b351c665424f8086181487240e78afe15d403784cc81073174041838d01ce093c50f886d17d5093e1c6808318ba15fc1cf8575072a10345d8824f000a01ec172886b099210341c68bb118ba020c073886d0e56118c651472b8106310c073840d071a2ec4127803d000a01ec62e8395073e0b94435886d1702118c6838c0d16d5093e62e840d071a2ec404281cd03a60364158826a81cf310c1c68c5d01060e7c0e8839503a6039c5c0824f081a2ec423b84b705ca12d445588e5005a016403f911d072a0e7c17288ab11c6239c1cd803d01261d143a190530ea21cac5ce8b8d178230545af8363158d1cae2bf85750ada15ec5d38cb7217e4bdc61740e781ce093e3a38c5081cf0e340738d3101063174303867081cf039c0418c5d237e10341c68bb118860e7c0e6839503a6016403d82e510d6093c395486b8c6e4552395cb730e561a7467d8917006e340a395c1cd03a63234683886b0e4d039e0738c430e8e001401e805918ba020c3038b9b0062024c3a1905324e601e4653918b23d6348a073c38d18861d1c002803d01ce01640108c5d0106181c1cf8395176201fc03d92b705ca2e8c04987450e562e345c28b7f19ea2e4a395c39b072a0d8c0e789dd194630545e08403093a02b443c897f0e5626aa4eecb4b13ba307c5948bb49697337c5e38b29893a2e5a4eec39507360d4467a8363179612744d540e780b2008468b8bb100fe01ec073474796522e445d18b6725be020c5c88b290062018401e8b930372025c3a190e723362eb431a87472162414c62e838d170200142178c4309f6155c2918b8500ee01f44ee8b4a97232ca401a8c3b18ba0e340e681d3049d2e0601a8037039a074c4368ba3049e31fa594c38d223a2ca25b9c10f17212dbe010911096bf02b497a4b29800a10bc0418c5d11d632fc62e8083085e00144758061007a024c3a1905318860e344368b2916960184049874321ce096c5de8745216e10bc5b992c517021be45af8b6e969710bc5d488ab26192ca6030803d01261d0c829800500f231848c58c3e91d70e7c1ca865b0c661a2c47584bb18e523ae2bf857511d61a2a4eec57f0aea4554475c0f7098921b623e922e871b0e3462147cd92ae06cc8be878a871b0734008800500a201341c687cd01ae0a2c027802f17ce30ec94a8c4a8f9b00440028051143d1e663188798871b02141c6823910d90e360418011000a013c0268051073e0e342ba83950ada0e6c2bd87cd187e23ac23b90d30f02425c37983430a7214540c489dd165231fc66f8c0d17f52ca60da90b491d71f340088005009e01340288b29021e23aa594c0830022001402787cd00a200bc4ee81b5012e1d143a39091216e3a2c5948cdf25aa31ea594c011000a0144026804f11d615ec2b68515005e2d2c63f84ff1052324437e838d0aea0e542b683f90b7632641f385b316512d2e1958957258a342c37e92e91a252d16302931492af1814958494f929e255c0988964929f04dc099894e93bb0044002804d17cd23ae67d8bff1d9e1ce4673486d80220014027826a8f9b118c0088005009a01445fb8ca313ba0044002804f00a231fc0268bf7005e0e7c1ca8c95096e1e0466f8bcb212e0cac98b834f25cd020e3e6846d0f9a020c62e844520ca309240fc20d009e00b23e6cc59010a21b420687cd005e2ec413947cd968a21b404187cd11d6207c206842f176201445a58cfa91d7020c43687cd081a23ac5d8805119861a6468348eb810621b45a287cd18ba23ac5e78d3d0d32332a475ccc3194623ac02f8cc31796040c5cf8092979f184496b4b9f998622ac5e7481f896a32ac02f8b9f096a13045e881031a06) (q (ReplayFast.packedGroup 6 0x1e6e039927e86b7011c1a4424b87ca058c1f292b715ce0f144a68949052e28241ad81cd0776092c1b98b1d062a30fc88386d50f360f7c7e9ca871eeb1a143788f59a0724e3a3cdd1110bde1bb4126836484970f9418283f10f861e8c95b8ae7078a08944a68949052e28241ad83bb1eb20c5461f910706861b540a981430f3602140468b370caa09c411c824b049a446401685ef019a126405b80dd0d0a0b5a7acc3e5060a0fc43e19037256e089414b8a09163a1e6c042808d166e195413890970e4a2e6c7ac8fd9253a3f4a3cdc305044a0a2c19192b91f2236e47ac826904ba3f647ba85f90c4a087485b88230c961114270879aa5730f9439252b787ca0c1414b8a0906b607341838eef129a25241b98ccf16394ac62cf8c82a4eb033c159524f8de606541b34fd78b46157269ed20f0a6d0d6e182835a999f0c5488387bd0e1249d21adc3bb0792058c6678315044a0d141a1812914b20eb41f786db0f8a2d043b6835a999f0a5c0b1872514122c741b98f1298a305ac7464ab5833e0c5c08e8342940b1a149c145618ac21c4a3cdc4e71fad0d6e2c681da859f0d6c3884297879225244a68ab5039a0ef40a48a05157a0eac17f924f199e0c5462883430db21b5410a829715ce0f7466b870b0bba34f214bc279059e1e6c14b4ccf956a281455e82ff0292493c1d58b1d02c60f241f787c30f8e40ec81b875b17362d0c5cb8a870b4626145cf938f03e2037436f867d02ca16ac14f81c3199e1322502c305156a05241de9373140949d618a87bd07ba1c2c66b4a05956a05241de8b3d129a25241e48b1d0e4a058c26d822506860e441cc831724ea2b9c1838fb520d6139c06680cf0caa28140165275967a136c4a689490d0a49d43ab882f0d5a199c15d80b9019a033c08a802d01ba038c543817f03f549d681d90370de22e6c5438b43172f060c0e04ab5879229641d69275157a0bfc55a8b9702c60fbc3e1905f207640dc54385a3173e07c4955c6df02ca4eaa5e3c5ab17cd2e5e55a9275157a0bfc52c83ad07922c740b183ef0f861f1481d90370eda2e6c5cb8b431682239c2d584ed178e2a1a950c08504e94a7e36d8348859f40ec3d186f1059e2a1a55ac3c914b249d4573816315694a6636d815106914a565cb8b40a4eb49d494a872502c6450294ad27514b20eb41e48b1d0e4a058c18283ef0f8640dc5cd8b4311ce2a1c5c98f12a5071b7c33e8716a4fb2a1c3789255a4aa1de293acae705f229641d683c924ea058c1f7527594b20eb4937c7c524ab1db4929c9171679493e0618b3ca2b305e487e50278db208b41a44ab5957a09e405f82f9075a0fbc81387c50b1a1db43fd8b41156a0a5c36d9158a47708941a44285850a354a6a3cd470a6d218643093aca46f10e42435229a16a245a90fc0bf1bd92ad6094815103b6075c2c680bf1569482e0609022a4070e4c15d51f9875a245a8fbc06f00ee06fa8e1c6550e0d341e683885ca37f10e426351bd8142071a8d4c187087a14ea8d1c0c309aa465e20a8400a3272e7c8c2d03903e145fe5cf932103e145f63b682ff22a9456610a8348a2ab1f141f751518426353a857d38f215e2612473c18311cd45066378c710f792ca62508fc4859f0f7c594818104720b3c06e81faa227160c83051118e160a041d25107877608cc36c83448de3168c3784d4b9a96045a881c17f245141be837877ca1fb03d48a8438389da459a1adc38305920d6a879c3d103e5418e07b91f681e7074418b906281db03cc07650e984da01cc13a4d0381c60f4468150df8f3e1dc2869d13f002244ea862c5970b0142fe0a18153005942d683683eea0bf06044734e2fa07a0fba6b2d03d03e5299e1e283c714cd358632d82b4940b091c04f827093b328140b989d896330e641c5834481db03b401649f393e62c640b68a6c9abb0c643614d53892a19926a7c3170059352e39f87c89a8f15dc2614d3587e634d40f44d3da0ea49d41d24d35809a0352698c1e907e6349e026913a9a4738bc6f68ef50202388a68fc10b1bd91bc607181f286971bc41a54d1b874a41d414085ee9a2f103c68f4d1380a2431a687c023033d342e1878f00816702cc1444ba98b2a2ea2683c7cb07d9340e2d081f299ff1db448b4cfb87be0e9267bc16503812fee1de8bfa99eb05cc2d081f099cf054428c4cd78bde1bb412983648de30e6415d46ed8dda1bc42f74ccf899e021408c4ccb862a49f2663c3bd07e5330e1128274997f16ac2644cb7887214ea657c3d3270d32ae31292a096971c745a548e38896238a653c05f19e9328e0e693d08fa7017c3e947d788ae1f5a265c03b099532762309184992b181494f455988c21562648c46124a53236225920a97471b6c5d14c878c2a1092641c3d326dd2e362ca8b8c98ff17d445045758c0615d2608c061182131ee27a93b098ef13b49d44c738b464d12628c3bd26bd310e1d89342800f00c40034c3f87764d7261dc46d250530be01f92ee985300ec91d404180824a62612c0512325307e03291a298330ecc5de4b9f8b462e7a5cdc3cf1735305602192c6981b18ec8aa4c0580da4c325ffc463235120a6020882897f7165499d452780d6149a5fbc3db23b92fc61dc81e691cf16bc5c8433b8c26239a08fc33b023d21ae30a886a97d712049274be78102417a5e8c05722b12f3e1ea903b206e) (ReplayFast.packedGroup 6 0x494e136944704e540fe1e485a30e3a40fc1f780dd0f8640ec81b81f1173e4e3c0b286df0cfa41e290dc67d05dd473631b85eea1bf40dc6414bbda6f6437c5de4e1987a60f3c56642d185a2386281ad03d19e9386655e93bb02c61c9470c4773848a41e2168c2d1150e296455e903515ce0c2c1ec83b30d222c743b9827724a51dce55e903515ce1a4458e830b07b20ecc38c83f9071649541ea85a3129a252414b8cf503e203745a1816505d619f434486870ee61b7c37587170bde2154329876d0e0e1b5c94a47738b561c1429c865309e65022348c3d50b460c2c1ec82450d221dcc3bf871910b60fe41c4838b06ca4a0c173503581c6510c9f1479f8caa09ca3b9c3dd048a0c2c348877f10b62e7c9c786df0cfa4e92348c30b07aa168c14b81f101ba059416dcb5f07322e72168cabd05a229649dd8b2f05fe0ecc1258b0502c60f243d387c30f8a40dc3b693b703ae156c0978c8314122b9c82f943916390b5e026921a85a329649dd824b05a22c7416b909915cd0b5e58283b103922af413c82d717962d0c1e586850b3e4ce216bc3cb157a09e4582831307620724504812f0ee6075a168c24b160a29641d88abd27760b5c38c830305a22b9c1858245206a473436f86fb0de628241368273168604bc10a80850b3e075c3b58771206e1d6c3cf870f02321a4414d42d7957a511457382db05a309e41258b05076207241ed868527c60f4c81b87a30f6e0b441888239249e0b5c1b25035848a0c2c1ed9034a88f012417651cd83024732896c3cf0dce44b45cd544586160ffa16cc2d9231d510e81d8296a88340ec81b917f073242baa1fc3690a3a0b5e36f8b430b3e1c5a169c2d707020b4aa1ec60d056d50ee0c49206a873058c5cd88e7168550de1d8858d026e076aa1ac3c307d942be1ea90aea867011c0ac4cf5879a33d2a18c6350de90cd61f49069066950be36b85eea85b168c0f8542b804a005c06946d1820a365a365c6d10b921b2a14cc3ab053140e6a0e903901a950a6266843909cd509e32e84cca84b00440ad5423868e014c1a2541d8036004406a4c01879e2e4e5c9876a930b168c1ea81f085ab0f545c9429787aa2612125c2d521320b54a0e83dd062a508c597829714122a1c1e3824b157a0bfc60087c302c61e9a600c5a3165e0f1c81d8b7303e230045a1541da8462cbc14b8a09150e0f1c1258abd05fe0eac58e8373283a0fa2a11c2d520ff0f641da907ea84319bc7854c0182ca3002a0fd0a907e5507681e8fd6a83717547a4541987860fa2a0bc6df196d34f62d58d3c950705bc0b58a82846b054c11a8348a82b01f4174541385064e32a08c211041e0b9aa07c495227950363098672a8170c5436c86d519ad46ae38591aaa8131a1c34485ee84ef40dc13b94078cfa4e3a13bc3cd039640ec81b898506ae03743db827705d550160c8818b0059500e2ea8664a7ef02e49c64357879e168c5cf835703e14fbe026804f0691218643087a6a7c313d42c05173a0561e9e1d583ee8e7f030c337858b10610b56573917327de4fdc39283db077a0fdc17893e104f216bc82280dd07a61a1416a87a70e7e2cf406189bca6b31324263849526b1493e1ef924e940b1b6c2ca8a04a8032b9c7e9c3d31fa545fe2d183d522fd0b6e16d8abca2ff40ec81b917ea7ff0d0c30b8346a7fb1b7c29f53fb87be0d929fcc07f033d4fbe12593f927dd33ee18a8cfaa7f345cc1de936b27ef092c3bdcabd15ce2a1c17a827907a6038c3bd4a0582ae410a3bdca050de10b6e17a8ae683771dec16d81ba9b1709b413a8073215504466c58110a7eb0f241f753f381ae37e29f8d0df05391eb603b8198859f0f2c81b87ad059e1eda8b9d17304964fbe55e8ae705ea0c3c9f6c72502c63c029f5c49b18294fa61ed9044a7cb138408c517394b22b9c17e93e104f20f4c342917305aa1e8c9f15173a2e64f9270cc0d70baa2cf43378e18a2e70f6c8b953e78b5a065410153e595ce0f4c9f08a59150e038c4c2903b27c520962d78824a2e703748b953e38766494e3b59252a7c3092c55e53bb957a02fc52c50e9819a0aac874802c891f1fb43ad84a9022a123c9dd53dfa0da0fb29eec4e71e754f6e13e8307056920c626d82fd07a61a1441853d99e6e13f478b53d1a04204629c3c58d270d4f2689f8011223d05fe0bf923ca76316341d693878262076a9c1c06f00e60b929bcc18526f14dce1dd823124e94dbe1dd8231256d4dae1ed83fa8c7f18fc34551938dbe05948c95369818207629afc57126bb033405b5355a1fa48f29a2c4f30dd61b546ae53438e320ffa8c2c3d50b4646149c74f5987aa3d629a0c31506c54cee0d58d84a66f07fc03b9044a6470eec0a980cf03c54c8676e8e23059a3bea98fc5650ad2133298ac07103314c3674a913f05714c0621c85ab09854bde1cc82b2a5eb01140544d478b56351a977c01301f54ba627c85808277140409d52e78b420f545cd817323094b761e88f74a5ab0ce41d252c989c2045a963c2811aa545662d781ff22b2411295cc65504e14ade02282b2a53b1b7c38b4f5984fa0b9483e80dd0cfa3d644c242338466277281cc015033d092e12587192539092e1258b2f061a4c8c81c8a8704962cbc58e83cd1eea2b9c818c3d9061a40c294ec24b165e49fe18683fea073092c597830d07b640c27ecc073226d))))) (q (q (q (ReplayFast.packedGroup 6 0x287a9dec5a327792ed61d98bb4a72701fc9c94ac5879e2b129efc3ad27bd08ce3048232a9d7415c1a154e98b1222caa73c3b303b94f7e9ef81dc945704fc51554e58c2a431aa71c3c716e543b61e390eca1e7038c879544d8b5614da58cc86b163115be2b7944ca9c301fc22147778eee16d2a6fc6450bdd5376571854115c9536e5958541165952c62ce876b0eda40ec40781f3020e16d2368c6d1296235fc0878e2a850f0a1c332434b8696109aa6cc5d308855356a6a859b2902216a5b3cb670b69535e2cd84aaa9ab166c9ba54d387220e1c1a251c7a38e1332011c023002a0352090c12102b5529e10694a6a9a3148421854cf87921da2261c5730afa130a88ac3b5222953362c4897099f7073c67d54cba17e0fcaa64c3ad03b9529e10882b4a7df20ec38152a3a7de44ea268c4d1294d28ae27a92a2943b28ac50e82f9142d28ae17f82f51455531e2c385851381384e148828f1c25531685d8425103218541a4509d8c564272a46d48d1369530e0a98426a983182c21554bf8b0a2caaa5ec22b00aa0d22a5dd4bb1406152459f54bb8a9e1504503549387ae0f6484b434b80ae0d2a8a8cd771b9e12846de495192a2153c4c04153877a054c02881e29a3f524c68f4347877a45441a38345041a42faa5cd1350a69481610692049157190c89a88aaa9470834a5154b78182282a463c429002e17ba437c8c710de0bcc43448c785fe0be446352a3862e4a8a28dc5d30a3552d61e383eea967012c21454b18da2040c0838d9ea95f16242c38a52a95b161c4e254ab8026004407d44d189a2137c4e254a989b22c7aa53c9bf09b22cc268dc3bb1a3552962c4858514a92ca65948fd4a947083c13554a18eda3062a4fcec9052a3c2aa4ec6110849344e3088d12a9370eb41d58a249c4704040828d6c8eef1ddc0f846d19c461b4477a5499818602fc508549780d20e7aa4ac14d027e43f21a5c3bb00a201541a55493a92637d40848d9ea92704340878d6c9a3f3bd468f8d96a92304fc0a69062a91f060c29b548d93360bcc4c7548b81822872a44c58714fd521e276913d095a14daa42c587164d353e1de81cd20ea353c1d25483858e0b0c77354818f8216d2a3fc59d078e51f62da877703e551ee2c38585167151362bb84cca85f0eac4c94d4b9a960fc2687c01b1a1d1b4e369942ea6f7306483687a68f3b4dec3ce8c8285330f142d1871d06020ea413c8c8310aa21743fd944d0f960a6419283ea977b031c3378bbca8f3427c0e3547785a2272aa3ac60f27674ecc33849f3862651320c2c18504a20da24ecc9d913e531de2ca8c768f9b00dc3e654738b2a07a2a33d1ad28ce17ba977c06f25de02a28c7c245231e2d7aa38c07d215551be3278704a4ab00d492a4a8389ce131a1c6d46907191eb6a3487ac93b32a0c4ec466380460c6c3315275844e49d2a36c0cf028e078a091c35f024551ae022911ea8d3008c00e80faa8cf2dbc01380faa8cb130425d848486db084c014801f03360db2a31c6150db9048e09186bf0641518607b82e8a8bf4264187545d8ace45baa2dc60f0db941468288b9aa8b31b6c9ab512d82e644b2a2bc1650dbe037433e829f28512e9e2ca83bf019e2e9aa2ac0c127a2245aa20c3db25112e060718b808de30f4c378526f876e36c281fc3dd288106ee1e785a302d606ec0f845618de6066a19bc3a9066d0b46168856085a716ac5e742d184962c1416882d3060a09141d4903f21322a1a169c2d30ac30b44937856095832b041b78acca4df092c9378b048ac30f940b18f12859f40dc2b082ce85a70b441258b0507ca058c18283c907520fbc3e1940107be0b4c57354538dd613cc29a54518b2a44f20bfd0fd02fe00b235ec6410d79513e26a8118a89b09e41d78730a893174c3098d8aa85316aca148cbe8ef70dc419b42d185a251243bd8b2ea3270f7412283d50b462e748c983648ef749fc16883b9270a1deaa25d0db0db9512659783b926d5511e59e866f157950fe34a8ef6a7db08a413653338566196c3098670a35b009400f80fa9c3346b46214a7587964cca3d5c7ab18851b0636084f50641299e38c83fc85a30b445338e19287e29d2577c31d06c929d60b1830704961c949f68f1315de29d4a228b1d06de2cbaa22c307048a0f747ac4a75860a29d2577c30515dd48962b29224a0fb0c1c12283dd20f91b0e23c80a889ef13dc3614e159bde3c1c0868eee9afb3854086810f1af947668ec826a9c2b38540848dd2a87f4264533527d8046005406950af8046034a7e9d03b206e42ba253c0f9094d3866533852d05a126f617e89bc94cf2b9c1258b051fa6386452c8a67075249f27e9ce1905a22b9c5978fd328730c349a15339861a4d22914c3ad24514bc621c848a9c333864573433586260dbc19a4e19a6724bc452c82f904963864582526f86de2c7270cc3ad1c322c741b7926f07d14ce699c8b2ea7c70dd49ef8c42a5e34bc49f153e78de61c129f1d33927da0c1417e8ad6a5e32b9c1258b0526720f4c0b18a5905e20f7c1d88b2f05a64bc29ddc04501a54e962e9868aa6734a0c168529587b60fda941c30d07b641ea0b7c16f22591e8e18d836685a70f4c3d1903725060bf434293e7032a0374a1f823905a54a0e9588b4290131b9c404521ba07640dc14b938f01ba486a3aec75d07e1495622b863110a5) (ReplayFast.packedGroup 6 0x329429e8cba979b47cc11e82c517a62f3429e8be297a751946314ac784b22b1a1c6c259071a2b1e629806d18810e3612c838d188231241a98c6c871b10341ce839704b20d941318d3f1836414c38583a10e1208341c682e5158e327c8f982c517be18f42fd85ef179a184c25a908717b6126c5e94c9f881a1c2c384820d17860b1c65c863d0bf617bc6528613096a421c65a849b19592b1e11e8ac7178611e4656810713290e3612c8d3f20a60e3411e8c40871b0964620825904c634fc60d82c5073a0e5c1b28579071a11d48b784c10f3234249088c06871b099c12c82bf073a0e5c1b2840d00921c2c384820d0e06185c2f7840d087e405c8ac838c9837414c64f8cc10c4a472c60d8dcb104642446e98cdd06a602648d28cc9009238e466286191c7f11d42144e398002012490880090a7a2fcc27d8cdb068206f48a14dd3a0a633046e588232122472c60d90e70e1615f41d185730ad608348878cc9081a190441d86bd0bf611e43098617198a333466a841719b5372e1068dca9a7f098c12c8267041a208469f8cd1193e33046e5cdcb19ba18949288cdb0e164be46629191102a335431d850319b21a5c6664dcb8c4a192c8c885f719aa33142fd8503199a467c34b8cc90c7a336269fc82104c609641338bc518b517ee3858709041a102c30c85ee882f17ec27e849b082d33a616184c117ad2f16024870b0e120834674840d1b9618642f7863d0d421a643548d59178a34fa6e5c40d0e161c241068dcb0bde187431e92570d3234226e5c6130c2e370c31286a11969370e35092511ab533a61d083971b86372c67482bf05ca374c35484bb1959374e39592f919f133a66e98ce519421aa467484bb24622f2270ec6230c4a32a26e9c70b1ba6376631d868a9ba7374c6ec92f91a2137661a992fb0bee467467c4dd3995227bc6524dcb8e161c24106840b0c3217bc31d8dcb0d4232d428186a91959372e6e586a10d52374c8cf8d210a0634626e9cf470a0635126e5ccf3114217cc3548db29b87370c34c8d249b871a643508d5913de342428186a91a7d36ce676850319d136be68e8d01089a2db26c2d055049d35f614890e499371854a784c998e3e4dd2565c66f138927be2fb844b22b527b61dc81e28d9b13f430086cc907b148431686e886730ce498347b397ce1ec6256913c8ec71a143b445cd878e1674255452b8b520f6c0ff4379a2361ff2001c6fb00060de41308eec86f31ecc22286fb21121bec37c94ff0f66000ca82950706f2118c6d543799ff63df46e18fe304b6097c25b8f5f1f4238fc01a93170f0a4b12001c6fb0f663c8c37d84450892000c41d8f2e80071bec23180030a56099c6d540038df61be4a7f87b3000611242318239201240447618dd9096e0d4403481b104d249047218fbf096a1bcc16182e904761e547458995060a0de2295c6fb29fe1ecc22484fd0a563d8c75d832d29f514ae37d86f929fe1ecc00184fd0c02118c2958043065a4b14a7d87830f123af46c89053107a12dc13486cd1c3a3abc2e68c1e8a571bec37c94ff0f66000c11c8c9b1d4232647678daf06a212dc2598269248238e47ab84b50de614ac16184ad05d22b2c2c085912851000e22284cf2a0e53f41338261248220ec28f89ed08b63fec7af8fcf1d721ec41a8806903621d8c001931893db116c7be47b3a9fe1be437d90590f6635f4222844f08d227bca868d851076543c0d889ec9b0b099c12d8db293df372c1308f7e93db211423484451b6636bc5f392cb065a52f402a89ef1b0a070ca7889ec9afb11148088f8104c2096c12f8dcb1ba650447678fb510764b2c0dc92c52a1e01443c5805d1afa4b923d9d0590df61ecc79d54fb8362172a3d9c6fb0f66113c79747b38df61be482c950d29f611143d9846921763b3a3d9c8450df61be482c950d29f6111485d8dae8b970d441bb87b10f66414c2e5550da02211a44228dd8a9f71bec82c844510765434a8747b38f661ec488d905329f5543e75e8469108a3642a86d4ff06a254324f7d509038613744f7550da9fe111432986fb108a10a401780552a124c62a85c01708514166222924d20b2111437c863500220154221808929e2139a82ccbeb20b21bec22b8f2ea0b31bec6d54fffa0b246926e5cdcb08ae11a47ff4dcb9ba6113c6e55509837206dc6c254fda9fa3ffc22d8fe2aa0f541c6e1845b1ba5541e23484631fdd541622484571b8553f6217844f29f9540e03780a8aa0300d404954ff8df63c4a886c631221953f67f784491ffd3f3e7e78ffb1ebe3ae47be81b106a20cb41bb54fb8d9a173495646cb808613f419686cb2589442e8858220883b010c20e4e77866239da111c043044542d685a901ea9f30cb44d447338b3a1c6c2da8733173d53de2d2935a96cf166c5b35425803a5092844d0890372118c7e750899b8636e422481b11b9620ec6c8441da1121072a7ac3b529a60fea365d10b0d953d8e7b184491ebd53ce2c981eaa9e3164482153d5802600440519478a3db4f54338870b23d905be189816ea9df139486e54ed86021e9a9abc31526ad504e1b783eaa26309e48988c82a7530ec40ed53698b1e4da25d1c59527511f5e01a87d68d0f0ef45d14575807e15d227bc0f128250c7e18f84f6850b1a1c1425411806a3b3a3c7c06d0f1d2dae1ea8b6aa5a7010c9694a1fa822)) (q (ReplayFast.packedGroup 6 0x17c385857d074615cc2b5820d0816186435e8ce5242615cc106840b0ad61c2c2be83a30c321af4672838d16ba099467584170c4a20ac6788813054a464467648138ae60834205856b0e1615f41d186190d7a33945b18bf50c8f00cc064441788ca11646708ce50c8217ea0d3c38d005e2d74650805f183a24341328ceb23021e5c82987491042105c2368c7f19e22d8c5fa8033034d105e4868265005e33ac15284170d3e33b220bc90d04ca00bc6758ca1183a46043c89091071a2d7415282a319da2e5411b864708b2105c67246478dbe249c20bc4170d1a33ba11bc0310be6228a017c90d04ca0e343858709041a214c36f8813005e32c4615805f222e06b43c887970e922ebc6808403006e02540478daf08be103469b883906462e8411b82290c8e17ba11bc62f040e0bb411b8d510be2184c3598d492366195c25a8d4c9743013c5d080fd096e2f5a5d7c2651962445c3cb8749035a1b7c2fd864717a20c8c41c464784ca32c402f82a3174200c404780fd02162f5c69b84b70976191a017c90d175e00ba5eec68d19692ebe3468b4d18bd149e6568ca51aae32a2017c853121a204c3108b4d005e32d460b8cb90be61a7c02e81ad17ba192c410882721ce1d242938bdf175d2f762328459175f105c654402f969a188402f809920a620840178c31185a464434f846508b2105c6114b4d8e162f72017c05f0132414c41087970e9218840d68839064611b44248095000e46442f8802f046e0a941518ba4882f18f42fd8416902709941c68b6d16ae2d345d78c1b16ea18f45b284551025306e385868d16e22f76152940c975f46048298821071a1c2c384820d0bf62d8490c89ef08ba2d945b4840d0bde184c5b8868d096a2dd2429c90d04ca0e344298baf16da2d5c5a68b7b0c4a472c32090530bf620848648b60975f1034385857d074615cc2b5820d175e32c460b8cbd00ba06b432086bd0bf6185c6528cbb18362f7a5d7c05f17ba18743208d55186a472c0d6879720a61d24410846d175d2f7e23292da97bb017c206870b0e1208342fd85ef0be2185c5ee8c1f0c4a017c1cf864b184230cc5ef8822983f2f746158d011aa206b401b91e898371d145efd09117fd2f7623684631a01214e4868265073a0e5c1b1838d10a617ec5f28d8918362f745b68b57250e2d825eecc1b17be2f7260dc709185630d46118c211c3a1bd428f8437231a27ba5efc351035a2f7c40591cb1a392f7e38487950f2e0d343a49183012a147c01b86f51a212f766588c17195232940d685f725f9214e1c68d89121a099430e885319622d5c60b8ca908b22f740d68459000e02545c7803305462fbc5b18cbb17ab49445ea882090a718741c68d89121a0994429863b1aaa2dec61a8d2d08b2472c0d6879720a61d244108baf800e02549288baf0066359c1518b631815214e30e838d1b122434132839d072e0d8c323885306a22d346158c2308b2484c60d48538c3a47fc82988210f2a3a2c2e98265071a1c2c62b8c1b17be0afc183867310a6309c5b68b750d1a2dc2429c61d071a214c5b6919116e1214e2e9861d035a214c60f837698af18741c68d1d1a4a315c34a92511a661bdc6944c5788da2d925efc61d23fe414c4108265071a2f7c60d4c27871a06b422c83771b5e0c8c5e84c1f864600bc11b4c1b969a30ac61884590d2a494461c86f718652f7e5ef8445106d2f7e567868516ea353422c8b10921b0e34139864f041a0e741cb8363071a09cc3068bdf0e161c242fd890d0bdd249e6508c1d19ca204c679490d881a2f9432a85730af2103429f839d072e0d8c48689270dce33cc65e835118692f965f28b6108ae33e25f2c44908c62d925efc70b0e1215cc31a86f527ae17ba5edc06519552f4e230846719f92f362338c56882f12d467e438d979a0e3420b846118992f361c68445009218642144bc58dde14d25dbc45518a52b1e22a846119f1105e1338c5a871b099c1c68ac7082e3472563c38d04ce34fc12c92591961105e1c682671a7e414c67582591962098c668841718561c245638bd70586019460f823b013218741a78bdf1aa92b1e133825904c60e34668840d1a7e414c6758cb10e1615f41d185730ad608342608d4d0c560b1411e8ac706a61af46aa4ac79a9a334430986931a91105e034880b06a2462c68e823b19d235321c6cd3f21ce414c1318259072e0e7460d8bc5104642441c68363179a18948f9841700d24ab48c58bc919de47d42608ce4882f1c242b98579183a2edc5638c35082e308c29b806d0dea462c31d8c30882f1c2c2be83a30ae615ac106840d0c821af42fd86130c2e30846168c33082e12dc6134ac786a6467c11e8c23058a1304618438d84b2098c69f8c1b178a208c848838d0c3a18945638e1c871b09641318d3f1836414c384838d179a47cc8ff834f17a62f6c5f1c64117bf14cc37a4bdba1ce414c8c591ff069e1c245ed86f50c76443c6924bdb8a3e10dc6294bd39a7e414c8c58bd3179233bc260925919c92f4e69f90532316439c04c8be51ac613048878d2c979b09646204ac784b21034024870b0e1215ac2bc820d0bf617bc6528617045a32ec4148bef037a0474934438d84ce09641318d3f18362f14411909120a61c2c2be8709074615cc2b5820d00020e34563840d0c8214cc41d86bd0bf61bd430b834f179a) (q (ReplayFast.packedGroup 6 0x1dda5c7c8371e212df62d38d16969b10345be8b8f1e5e1bf40018f2b1e5a3c1435984631b3a099c766832d16992e3e2248b7d881a102c7918f150dfa000c78f8f211e061acc31684571b360984770806d06a62df48ff4b838d662d325bec795100e20f25b6c20904161cc25b4c3050d5d2d6e060932c96b310342058b538caa029c2444b5187920fb25a6c6030086442c366408f81fa023a0d6c05b020a11ac049405d80ba00d40d6809496930ee45d44927893a2d6248ac9151d26149479649158a46148474e490d921a394c27e8e5e921b140427f8f1e91d314549b38516909f17fc6be48298cb64e9433848138086106a3ffd1f5183914f629e908521911e6603390b28d7b06c43ff45fb869e147c3cc45cf9042439c28dc6231821105e0308033036602521fcc70b05ba18fa1c6c7cf045f439c608402f871a00bc12d822f07f219142fd841708c2118c5b6441796c211b4680422f845e0fe219dc05d035a2f7a117c20d005e228c309822f04ae096c19d8cd119aa333434684b519b10cee106802f1146184c117825b0a360cec20b451b9a6e1a8469d433b8d421a6425a8d58845f0cec017825704b608341178617114623a468e422f902600bc12b825b071a083411783f90c8a228c2fd85f10a361a7c6688d011856043c01b849b00ba1d3228dc4cf091a4fba1fcc33b18a508be19d802f041a08bc30c88a318a508be42786bd102600bc12b890d0c2608bc1168ced1a0a33546ad8dc3021e208c41390910e92146c41485cf012e13ec60183f918592436427833b005e095c10688a311d31aa466448a38e161c2420694de909f0cec017825b0e161c241068d1d1a92103432286130bdd1af6017825b04ae213c19d802f04ae1c2c2be83a30ae615ac10688a30d5218846648cdd19aa103430986bc91470cec017825704b61c246688d1d1a921a74206861315223532427c6a50d3e334219dc38d16a20cec20bc02f04b6316a19dc02f04ae1c2c384862308b20cec2058619220a105c3859191109e1a643388d58909f1c2c3388cd486771164030802f04ae213c19d8cc119c233c4451822b044a27bc01b88270e92024c0848103172a44ec5e4433b80c2323419d48a38c2e1c2436e84fb13de421428d433b8372213c686802f04ae331422c862300c210d43f1874b012a001c3508033173234145fc83410675214e384864306c21bd2427c4590c4601844864813871a2d42306c46716d1146e2fb8465236108de03b90ac805f08dc0178c5a87f306948a142378c9e0834306809904ca146c624838d0e161c242fd85ef046e33e401b8be5102633241c783970df619541fc88e91a65204e6548d2d0aff445c293c7970e921f4a11bc237089a2d4a11bc2371a2233141c783970df619541fc8d1517ca23a211bc2371949146e0178c49071a08345b682650c1a193c2fd80990e161c242f7851b16f62f945ad838f072e1bec32a83f911d22df228dcb57046f0e5c1ce86df06a60d9448a40998e161c2420691cc805f3124017838d0c9209cc28d823716ae2d848a38b65013201945a48c1b09822dd2027c04f054644ea04cc38d228e2d94312870925f22084829809923fe2dec1a78be2846f146c1c6864904e608dc0308c8d08b2188c2bf841788b2018490942378a360e343248273189200bc1068237194a33e402f8417222e414c410881308d633f425a8d090d1a149a409c6250aff4644293cb4d1a09105e67c87091a22149c2998641107617c437a8445069e090211bc38d0c9209cc2fb8465046e4244411864b25f6187c70e8b4d197232d425a869f195908de624823708ca17dc20b8749104e4bec2bf467983722f7a20bc037189208dc20b857f97fe32ea11bc4650bee00dc38587090c2e15fc310864b10462084413909120a61d248d8911709f61b741158225068219e45f78cb5036608dc04a8b8f00b644ec5e1457f8c2e11942fb870b0afa1c241d185730ad60834409840d0bde1af430e864b1046209c8488749236215fc27d83410db9204e23285f7006e32a497d88270e92105a2bfccbd1816017c0d98bde8a4f1c2c2be83a30ae615ac6888cf9081a1af228dcc49071a19241398527102615fc28d884f0be617d45a68d5a909f00c40dc884e8aff15fc28892de8a370e34324827310a617ec2f985f51756356c151851a90a731241c6864904e6149c409857f10a611648a4485388b217ec4298031171e0a8c5e88b63197620ac41090e7236e32f431d8cb923764a8c5e148538372249c42782a50bea2d8c65d457f8afe2fbc0198b4d124d15fe0dc84590bf6015c451803310a60a8c8cf913b18162ecc31d857f180d249e65a81b90be6213a486d14524a1228e22c87d090a700c40198b829027149c1c6864904e631245ab838d0bf611548cf8b7b0c76204a293c5fb071a1924139852716ca18f4409cc1b16e9149e624838d0c9209cc2fd8b4d0a4e32a4690805f0be61a34692863b102634b2293c5fb0c32102c385857d074615cc2b5820d0d7a18f429388499ac61a347a345278bf618f42938d59197217cc02f881388da2122293c61908261a3434b85271a76445c96b8797174a1d24018841788da1f4a0d3c0310216024a017c38d121a09940178b5d194233ac60e805f0c4a069c67984171026338492b88270e9206bc5ef4813871a2d741328ceb082e) (ReplayFast.packedGroup 6 0xbc1ce838f068a31240dc88f7065a20e22bfccf1197615fc6b348f799760cb498988f7194a182c04c49af989200d44d78d2919522aae96287850fa526be01a80610fae1d143a190b721ce4b148cd86fb1acd1d9e62d86fd18e1144e289845718a5144e62d836718e2097c37d86530e1218dc3858b6f20ba147c37e8c491882319c3b38c6c86cf316c1b3851291fb33841968d0c8a271c2438580192946251a1b3cc5b18e200bc1c7839d06ce1bf41a2436798e2316c5f586fd06ce15e42b58513189a319c27e8af311fa1124629865301310d9e19186fd129a011c2b585790df60d9c0de811d02be2fac28943678dfa09841cb8aab071e0fdc0178367169a30f21b3c5790ae614e41ce839706ce30746508cf306b214945868305135d2d361968c66955700bc6608c79065a336a4a6c02f129a31f4649832f17d92536877832d06622fd24a3c64f23c525060178c970656302a0d3cc2921f6069a49cc05f2a01248e34c86a11ab211842818d08920b00bc2fc85f519251836236860c91e315ac2bc924491b700bc61e48c58a422cd245ec04700e2227e0de80a8913b0f1c1d6858903ba1db4a58915491070dd4616487b82620762433c30509c612aa3bbc01905720ad405790a28e8f0e641c58342800b00643a380048ec700548ba45eb82924dc22f3c2050c0a010c9bb441185fe1e9a206c4cf290100665ac801885c30c548bf4019803210341708cad129910362068cdc881f0c14358440d881a00643bb440d913a103c20684110a9224144a383a906ea166c1e483ed0f8640dc2f08c99118a1b7c89745d9875217622f0d03b206e40744a08c9885d70bc417545d986ea0fb2253c6f32755103e00c892286730eb45a8412b8ad615cc2e040fb81ba03ea00cc019110500ae38d876280330b844a6871b06720064184812b00550ce619c84a705c2253443d859b10ce179c2f085d9081e17ac0e6802b28ce50a4610889f0b6900ae00c83b710ce179c2ec802b0bd60f64184827d0ce222f41d2907d15560c82253cb4d05c2253438d84a711b61a1447848db894e0b844a68c210ed20f4c47844a78032219c25348c985fa22ce1e9935286730b844a684e30e3653a419c88f090971c6c19c467587ae4b0a205c59b19050ce61e9876285133bac7a582cd1c6903eea4193208043166c42540198cea133c170894d0032162438d88db00421db440780278b3616d2010cc19127100664598c7f0bce176433980210616006467c802b16b2009c06a89ed02be0ee433a8ceb01f611140e688c90bce17842ec85eb08160a24a3383db19f60e9419c811f1da63c6c78593131e8903ee17084e680430ee46758cf907722d6401580210032009c67389ed02be44541fb83db01f533e62ca83b9004e34d25b9c3d516e533ae433840d004e4c7c69a489f901a40ec44f4ce987a644c264fc3b9269119d62f385d90cea2d3464f4cb5852a0a3c7d84be58cde32ba5a6c2e110f62532464c867081a130c17085e70bb219cc5a68867081a102c63f8be51a4234146a484e711920974646806d19692d3632a8b4c99cf006401380d499bb0b844a64cd98e3e533a66ac3b524f133462cd870e99630f3c3b44cad8e3e248a655c3c729d9327e7998c7f91b619bc49c489f918a227c4414c578ce24f6a5dec3c507dd2e8e97d90f904792e86098936892670ee49ce493187662ef245ec02f07420e3c18482b4913f251c68188f0912741bc0f9486785c22e8433e85e70bc21a2c433909905c225342cd889f10b61dfc3e08bc105c225342cd840d0816104445e83d503e20594a26893316e6224c5d185411261227e9c788c490cf0b844a68ba110f6179c2f0868b213219f4a74859b0ed216d41be83d5101e219c44f8cff117930d61dc83f690f7135c43d4c2da9c640f45ec4c2b8b120eb42e64b5996b22d32613c7f11021308ea50880e9843161c49c4b8187a22e0260fd03b21e5306e36d8ce6982f09141364c11876a4db2603cf051b3211647844bff889a36825d5c5ad291d2e3683681da96fb0f5c1b1487b89c621ea4a0c1650dbe14ea497cf2309fe398a425c4d90b691dde3bb892f1246212c4a0854f16b22272425c40d0816104436d926b171a14642b288b30252054480f889d0ed6152481b89470a6a1b7c243c59b19310b865a685a71756179c2ec840d00420064207840b004e1394a778487098a2df42c1859301ba19c40698bff01f60b844258267056d2ffe2f384e516fa1784892484b910624e445988db09b6212a5fcc66f1bf104ae010801902552f966a48d590d3233525d5c777125e103420584e509092e961da86dc969b24bc3bbcba5169a1ddc5d5826923c92f0e1ed92ea974b2e9422284e6969b2d344914ba5881a2e94224845b1e492e962068ba50816113c78b4b4d97f211545f28bc30e32102c5a68f1897f3102c5f2840d1e292f965e18719089211842068b4d1e4d0f9e1f38ef297c73c0c1f38ef097872f0c2068f2f081611247914bd78b522f262c985be97871ddc2068bc31e0a102c2248f0297870f9c5e18bab979210345d584611e4d2f26205844908aa3c625e1c40b04d22f0c2248ef0978710347794bb38522093a5d7c56507e52eae2068ba588163c525d0c71b12992e661a98ffe8eef102c3bb8457172b11246cd4777881a3674205840d08c63c521e6c59d079a)))) (q (q (ReplayFast.packedGroup 6 0x2d224a6c01927a9231e00c88c6928f0064a65434780320d1a4a0c0191a35248e00c949492130064a484905803251e247ec0191a9d23de00c90be8da7006436948f3803250120bfc01902fd23c600c910291cb00649aa48df8032502a46dc0192811231600c93589147006487448a18032456244fc01920c521b600c90fc81db006407648538032333a424c019175120e600c8a1e902b00645484813803223923ffc01917091e9600c8cd68ddb0064376478180324f3a3b3c019213d1d9600c90a08c8b006488c45ef803217ba016c0190059188622f93ea8c1b189402f85f9006a18348ff8621012a0dc495492fa8c4317e43b2460d8c4a17e49064437855644ea1cec05f0f4a24e21b3c04b1c7d0cee08290f4854f34ac979424d849a2e546ce424d88c6115c78a40818096109a02cc33b054e083c02c88a30c2a00bc1ce838f068a020457b820f1146185441c88da80b3006419d8081054e083c1b38649005e1c2c2be87090ae615ac2bc824d247e188c30686210646191432185ef102a17c44a6915b00aa208487391f5168e10dc6098b5500b2019c89a8361023a06f45df80ed215119162bc857d005e15cc2b5923f0c1a31f438487030c2a415c36e8bed09f606dc93285568c430a9c12685790afa00bc2b9856b247e18341b3833b010219241c7839d0c421b7c29a8af529d61c0a310c019054e09342bc857d005e15cc2b5923f0c1a0d9c040820f0e161c2464b86430bde17c4218460d805e147c2908523192e214c609424d80320d9c153833b0102083c017870b0e120e3c2b9839d0af217e4306861520ae17bc1a1861d0c86192c29a8823216e188457a8221049a00fc57486e71815188600c83670bf20a9c04087090e16083c19d860d0c2a17bc82b86430c425344672832b17f918864a08cf28c1b0d9c2fc82a7067602043068767129a188c8ad80551042209c873874923ea312419687d718662de403e889e8c1b00bc1ce838f068a020457b433b81020a9c1b38c710676236c626860d19ca188c2fc88e322b648445ae882310422fd41fc90e70ffd18362fc93130c1a19144718d290c42010c2fc8709212242dc4098c15049e088427d83230dba183c3378d208c8b15cc2bc8b6516f21bdc29a88c516f518363068c528c43208c45086f71a59183639c93130bf21c243118c9522b60c8c41188212122439c40991f509f6183460486dd04ba183c424460d981e0fe608e81bd008e21b219dc33b11b50e7e08380e886770a9c10788a301020d9c1cf825d0c1a0fe462685f10c42093c3c590b70e92208c86488a10c3e2dd46b1833b107630c2310c28b0baa318c3468c5e8c1b338402183f919de187c346853d19da183c678439f854e0d9c638870b0c1a33041cf86990c7e33ba1cfc3a1071e0e5c2b58781073d18361b38649005e09d41b382a7041e228c2f88be70c8a0204638860d189a010c46f8221216e208c864861f11e21b6431048f199b6357c35484b51a85237e1b38081054e083c451860d189a2f9c3228c710646319c310c7390c1e006438585730af21bdc36985390c42212402391429093300c3508bf28c4315e42b98539037a2fa2306d31318990206153836701022f4c56384b508da11845b0825d12463312040c367054e11b422a846701022d9468c85031a4218343468d248c1b0fe43508cc88103119c236820f0c92228c308884911be0204306825d0d423332040c08117ce1914017839d07420e5c25a862116e9237e6ac84b511bd212610788a30c2202045f3864508da00bc1ce864907420e5c3468b7111be1886025825d0f02362c46980a8854f0d9c324802f054e09c2289c36f28690e7e1fb90dd0e490a9e1b38c71054e0e7c45e86f70a2632f45f786212422329402588f08a2731241cf88bd11b62fa431285f921ae06dc19592110f1242dc745882306ee4bec1a9846708aa1bdc6968d451a22140c25a8848873f31046248c0f06a201a46488c4d0096415c47842a786ce00bc2be85730ad615e4482851318fa31d4153894d117a304c1a8806919220e7c640846708aa3b3c91f84b50a06323c3468c8a854f00bc63e8c7511e6304c0d88351054d23ce0178c93073a0e3c1a286490afa15cc2b58579117a145c5f6850115e61154381883b247d144e1b386490a2622f44a6870310760d9c289802f073a0e3c1a28af7158e012c87181bd11e1144e1b38513189223cc4828c41292e303a479cbcd099e12d423088f319de33843468db291e723cc65c8ca50a062f72479cc0f0c4a06c41a892ad0f2a3a2c1bb88fd065a140c6af868d1ab5237e2338d3a8a270d9c5db8c531892310441b8c0e86cf316c1b382690a2520e65a68c488ecf34a41968ce48aff2bec3378a948a27316c63883670a26097c2bf86fd16f115fe5ab802f16aa2d743858709071e0e5c1ce86c5065a0d142bf86fb16f515fe00c86df06a60d9447989468a27316c1b38c7104be00bc28988390ece15fc6494839805e31d463e83a1072e0e74234846308ae3b3c6408c85096e12d430586fb01322efc1778c8f06ca325c166835311bd15fe0178c7500be31f42be85730ad615e497f8c810c1615fc91f919f0df6325a2bfc02f18ea31f41cb839d0df602641b28c9706a62422289cc5b06ce31c412f80350a261d9c37d857f107233cc5558cbc907300d44d786fb0afe) (ReplayFast.packedGroup 6 0xdb42d283eb0bd2178c00b801f0052009406980d5223a164c1df83f302be45ac99f84ed0dee14e48548c2104821a2c8d6839718510db61b68900911330cc38c83eb002e007c01485a7189a07342c9884d20523a94a7790dd071e02a400f802900120664a4388911112030c6b68de3035e2262444c88911960db44674891923222441b688fa98a71bf49024c4d87d6005c00f802902b231042c8851509da066c8af8898988300a41f5801702b2176c2f686dd121a24f2619cc33187b169c2c99331039a0fac00b80290bda4cbc0af884d09f20fcc1c783bf0f6a1602619cc1d181300a41f5801702b2176c45bc5ed0dba24f4863890c8ce71c649b143eb916e1c741f58673116e21fc2f485db041a2404460830507520f1c1f78c090ce222bc1df93db1eea23b21f5c673116e21fc2f485e30bb6005c9a3909912020c1448888ed07520dbc18983c307d61f143d48c33115e164c85283bf218e24f41f9868b02521a1419b84fd1f9530ce5f68934986317a42ed83bf185b19c4a53474f841e08340048f011dde3b7476386fd0df63bf43a78efe8ce722dc43f8c2d0bd2176c339890111ae24d41b79420985b00244884c29a182471a610c20f042647ba60ec5a7265d22de48f85db0bda1c8c8f288b704d21c1c2d38be8916f1c8c0e3934b002e00a445b4c139cd213f473348b78b22164c0b048b599ee26122b0c20f003e00a410983d70ac222d2446c8b7111930263e2876d23f224d25bec20f002e007c10691d911a122d6107821316f90db64a183c907520dd41f687c3206e0694107888302de167c95888b926ea22d436f83dd06d9300e32a87028b7716442dd4ba39ca6112472a43e9860a0fa25cec16513092e1e0c4851c91eb169c27285ba916f21bc45b890090cb1cc443248b7913222dc014801710de0564457812f1ca123861d893e286bb14d429b86df02ca0d7246ec4750a6922de45b8371113122de480886f802e00a4109820d068a0d0c36d815a8483083c00f80290426304a088c5f904824bea004c5e90bb6083c00b801f04260834012834f18120024362886f02220d8c45b8345068e0d241da80d1037a37a46f580a90c0611143398df911ae0a446f68269061e37dc15f862517450906120882300024a2a45bcb87120104465c3886f010a00243628c09041a0f5c1ef83dd29a623d445b88e111ba232c17f81110de12e1e0048c09002e083401280d5170d2e2610782130de60d925c3cde9065a37ba437c00918120834107826b04e2084c32a886f061e0afc1ee8b9d06ca20ec5c3892b0bb647141264b87841e08346f48deb1bde35b46f981b924a921be107801704260834012834f07ae0d941b186fb107636c41dc80d11bd237ac6f78d6d1be60cb40dc8ffe8013083c106800907ae0f74437830f04d521be5c4834f1812300c00483d707be0f748d683870bc6176c1078017003e17b401280a9170e0da40e0851d0df2415c221886f183a03440a486dc983b37ac6f78df31bc637dc6f88461106d2e1e5c48017003e02a40d2834f181200241ef83dd070e178c109820d037a06241a18443170e30746f78ddf1be637a41958ffe983b005c01280d4970f46b4107820d1dbe3b147108b871c992e2600483d707ba195418788d090df083c00b801f004a02a40f381bd01a2378c6f58ddb1be201a44378c911bda09a46fb4b8786562382004cc031812083c00b8211042600941a7836506c600240688b89170e0e946f7820d1bd2005c37c92051bee23f46ef833f037a19ea47ec32b21ae06dc95f4009841e084c1b183651812176c00b8211003e17b4012834f039a1be49028c1d11fa0e9436e8595001203540f2400989f6083c00b801f03be06f42888deb1bee02a46f88625088a00246484c1d804a15ac1c78d349807302400b8211003e084c10680251bf631947878c671dae03446018347183a3bf461083a503be397c19588cb05fe23d2610c20f1dd20f7c1ee91ad10de38ca60ec025002e007c6048dfb01a20d1c6338c031e1e0c3c1068ed718ce3194108821307ba0e940ef8e5f06562402470c8b701c62372437c86f05862382601c1cd1805306e07e8daa98270d8c2b0c56106c9303e05392b8981706c46c34c099812235a14ac2931da60a3c77c4293852a0a4c7634c09818624d2601c3d7077241d2442c885017e22225fec07700fe485a5facacb13252fce00d801101a521de43b81f097df306c85d929897db163c06093de97d34cd436e4be1878e0be471790f297bb0f848ee4bd38b0e13642e64bcd8cfa1da25dfc7251e012ede1f08b58975334f426381650cfa46125cac4cf22c92de61dc85931d4a2de41f94b85a08a4cdc4244b7b89ea063429c4b798a562c345fb4b758b3a43ca5b7c3ad017e45f4a734b658e3e17625b0c439289903c613e80cd01e24e3219cc3ad171a0ce25aec0b920512d662d491dd003207fa5abc4e50b852d5601a805f191247fa41fd2c50d661e0c41f86e896a30d541a88f6e969b3ab41a98ea2813b028c04e802c9693483c8b74b478de6062429d474d806e117c02f874c961b02bc026801895eb41141c381e88f4b177418a85df0ba61e92574c05b17c118f632d863d0bdd2b1e86d850d0db91fe61e4859f0ff214a2082cf391c6a04146d44aab8b4a48aa548d1a1265d287e229930e8033006482349af8032)) (q (ReplayFast.packedGroup 6 0x36a42178b8f0bf63c42619c035187a3ce46198dfd021246ba61ec035021e46ba619c03518424b3c790860524b21e0c42790e5185b3d1c14585d498433d0461084551e8130ae01a85f90e861e0c049830321c930862fc91489813302460fc6a91e8130269188e35181237f402292590f064b4c790848120ca3d1c2ff884f05223c4401f821d1cc20cb482b8f4e98131aa47a086ab1ea61bf492c8f4f0f064b322fdcc090c6201b41fc87910fb647fc2fd910c971f3cb45c78e9c981f12dc1744c098e72398211cc2f1042a08e4422826c976b043c5c9c939220222925c4ce6107f2208a5bec46325fd067e00a8011033d2dee38f89fa96a332d4701433587520cd2430c2f310c1220e1d4888290f7163443d4b4d876a4daa0b7c37102dd2d262c888f4928f16b45bd48a38b224cfa3ccc4510f31088e30282228797033c45142cf87960b3a14cc1cb0531198e0e88662866b0f0c19a49439a1e40e246fc3dd11bd23162d588c490c30f14430434ba93a0d2a49ec3bd128d24ae3039448923300ec98548fb97f6530a119c607046523462768b60919f0f1c20842df8e9e247c16f82f1118f0edc46342df85e2007a163c297058e4e3a088c2df0222233c4658f4c919f0b7c1ed83d911da23048d6887f01c638c2088c38702220fd446384dc82230b7c1c3872502222336012891e82230fac2c983f30646083476a820f1dce084c78683450dfa1bdc79f8f4b06a60444222846120ae3c7216fc2df0bd2178c89142df85be232e38e891e918f17a42ed8c2c85bf17a42f182df070e17a42ed8c2d003d032e01d80cb21c922e622184c6914f03ec9908e31058a388244cc58f27bd0cde1b78313066d04061d683c70b3a30ac1f781011ac922461d690b491170f24445488d8762245a445c71f29ad222621c8b48910b030c9d6487189b6482c8fc486f9be211846fb486989c600aa1b1c4390bc10d1e1d48bd281b310e42b740d187760d0a012c34701a222bc1f28017041a0094120886f070e0eec1b183c911ae24d406c8cd3018e2e2448883731c162ed41488e0086c722641a3c0d10bd2178c1078b87068e4efc0c183e10d1623b448886851e1a3a641a88ee6868f083c06883e504822e1c1069299115e0f94120888507ca0d1c1dd886911ae24d438e937a868f22141d68213041a0d0c09488c1127a24442c6871d06722e4c0ed42118422084c6308c63074905ce49a858f075a17a42ed8211041a077405c889081a30f941208173068e21bc1dd89431132235c2cf83731222034436f871d0792007c38982f122e50d1e4a1820d07ca090494c893d041e150c607892a82e722bc1a3836307920f9412083ad128623042cf887102ca22240b989109113083494c893d0b1a083c1099341229e0e1c47683430252076c3b58c1f10fd21c638e88768e9f0c1443f43638bc617b49a386f51e2224443738942868f0f94120886f0776235c45783e504820d1c43783bb002e009406c8dee868f031c49a40d1841e22241b4401f89ba176c1078017003e084c106802516fa069446894a30caa21a43a78323253210ac446834729a60d240de836301a2222c37d94ff00063d5c7df93131f41034600b802501a2229c438921f11992236107820d0dfa1be47b88f571f223f047d083530c0a010c960474f89ba2344434888d116e1d3a446c6fb1e011d3e26e8b7d11a221a4a51820f111a06f41b4888b0e9e21c2446c4dd10d2083444648b78dfa3c02446cec71dfa3bfc72786030d66140419886cf0ae90a4e1498de9052237b2442c3c7078622e20ebc0bf03ad21a64428305060221a2442c8730606233a26ec213041a13741c38885068a432c468488b911622345a68ea6911b0d645a88f6691173e3c5a88eac858340dc3db82c10e29221626e83db118213741ec88ed110a083c26e85a310aa0f043bc81f326860f0438a867d01f522160e584dd07ae0f0448088d713e6244226ec8d707ee0e9c1da83b907fe240446888af03921c64107821104261c8c32a86fb129224ac1b285890b361374488831319d223b4173867d1961217e09788988f63139489c45618b4e4cd21f5c02907d6005c120888d077205642b085a9266a1ec22b0c24107d6158445b8017004a090444683b901a200a41f58159003e08340cc915f1116217c4428de91bbe0cac6f7488d84821c8c1f580170422007c01482131b62231c0ac88cb0ad615b41d283db0332457c44648cba69a0902463c2410e4630f245bc2410e4630f412083b70bd2176c108820d2856224633882ba9113083c00f80290426066c9fd819e8483090443f47b18bb6005c45b436d8b2653ba120c2410b52073c61988910b7a232c47d871900b222442f485e30bb617b446388890f620db247dc3eb002e007c46580a9048216a461988910b7a133c38c88990bd2178c2ed80290bda009446388891232067c92181ff01ba0e1c1e08c091a6a23ea604c5e90bb619c4108820d294e0aec17880b9022a1d6c3e389010bb2247a48ccc331122090444485e3119617b42f485db118e1c6402c83eb002e007c05481cf00520f7c0049075077e23ee0ac8c530a31232ea7788918bb6005c21685910b263102444c3eb002e00a4012815f181221341f983bf01a90db699f86f7155509062ed8017048210b4a7782410bb6542a120c91f07d630cc38c88991112) (q (ReplayFast.packedGroup 6 0x25c77541098522111478881090c1a3bfc76c843508d637f41518bd125be2fec06b44358c4a0a442228435006511ae01884450fa5042608482f10c92021413942579d3a2c3471a4109812e0bc432492a0812f095c77f82dd1e5a188c1078291088a3c4404b8dfd0062042487a40979e5a188c1488445012e3a7435e84fb25bd025e0198b0d1c6a040c79686230522111401981b9012e10d63a4886b104e49447a7425785ba3cb478881b90d76095c76c42dd852211c479c82dd073b1a5c7a5436783723c4216ecf11052211c479c803303721aa477f825705ba3b6484b8035069e4c6419dc86b1e9d0c7e12c8ed88523192410ac03320ae1c0a047c25d1dd500ce78882911e5a023c7a082151b5211b40198eff1cc20c7c76c860d217a23f4775861f069e3d2c16e9096863f023c7a082151b520a44796846d00663bfc73082571dd6189461d8749104e46447a382a51aae3ce434b914b1e950a4673082151b52023c7a0846d00c23c448fe8416842b085476c829100663bfc0478f411cc20974775928f1e210a460478f4108aa119c7968f390a0612d47a3868d1e95085601982631dfd02468878eea806700cc71a808f1e8202447a584bb020d024604786991e8100ce0478f41012200cc6d4847f020d00ce048844500663b640478f411cc200fc57482150e8a3d1c85b86110f1a0a2c84086991e9502460198ed9011e02447a04215811e3d040198ed91cc200fc427878b0e9211b45744091812236a402d86a11e8e41946fe93050d521a6422c8f391e9612d4796409180961a849178f468067023c7a08e610c32024401c80331bfa36a412c8eeb23e61e5c3f082151e5a1e6479c847f238902460488da904b202446d4808f1e823bac8f987970fc2085479687991e7211fc85d42158c320d9a048c08f1e8239840da90bb01223cb423881078d523ce2048d0bb088a4c5c3a190e700b642ca047ce61042a38d40478eff0122041c796428f80ae3b62083c8451b5200cc965805700a23b646fe828f1e2206e46178785262d02460478eff1cc2024479c92cf08fa37f40838eeb21760c7c76c410788fa01b485d8ed88123023c77f809104c23bac03682671db10246730808f1dfe085471a8067020e02440478da91dfe0e747304091888a12046d48033235e06d477580910e8a1d0c85b90e7086a171c12d8f11255e3b6211fc4530675023e04782691b51023e10a8e351cc2021401981b504ca097c78881c71db20cac0478f39020a11a41488f2d08e62562047ceeb1c6a016c9678dfd011e1d143a190b720a6086c110821f0516171c7a3823f22960a22148c05b01221d0c873910f04be3baa10ace61042a01dc037807b00f23a746d48f2d0c8e3baa10ac2151db2015c1488f2c85c7099477f405780ae4b2a148c2151db2099c6d4825b1dd639840da80330521085673082151dd6097c77f82e31e724b3c25b8dfd1e5a0c7e147803f04c236a408480611e2206e43c342e39cc20854775825f1dfe0b8c18f839d810a043c23481b5038e2562171ce6104be3bfc01f8445090211cc6d48f2d021e06d450f8b770e8a3d2c85b82e320363c444aa82f7185d0c7e1308da8842b01b477f82691b520c7c796847320ba12dc79c8f1108d2085218fc06d1dfe09a46d4803f036a0a4622b87d08473046c3b0421580da3bfc1348da9006a017c0dc80950e8a42dc9628f4f0e86439c3058c6b18da147c8868f2d08e612fc25e850d0849032e0368eff019637f40578c250d3e3d1a065c0dd00da31a40658da908d6042c34b839c819718942fc806f042a3cb422880cb014e3c4441b90bd1d3a398408e878e8197012c0548f110c4a20dc85e80ca842b012c03786250bf211d40548f1108ce42f4a4b80cb9cc206f474e406d81963c8410a8da900da08e479640cb81960a4479c40cb819638d40368f2d0d3a13047a54291819638d403684b71e59032e0368f2d00ca032c0838f39096a3d2c8c58791216e0c0c12740cb842a36a40658dfd008a0194161806d1e5a01d43938f390d523d043a68291049e1e0c3a8839f01561a943558f471ea60b7c30386fd0c7a0c7c016429185160a44604474d9e721a747a54727842a36a40658dfd008a01940368f2d096a3d2c315918b0f2242dc127828b01aa02ac42140cb80ca18140368f2d051e4c6c07f80ad0f06032c829849d231617ea10ac2151e42118c5c98f41042a3c84302803500be01b479688791c6a12dc79c810f176a1d343938f4b09360a2c604d1df1e8d21e60818878972701b47968b8f8d321aa42fdc5fb1e95085602f806d1e5a08547a08b8f231647cc7a584c11c692e3e01a879120a642dc61592e1109e11146fe90651e8d085601a805f00da3cb42398215171e38d41618ae90e8a1d0c85b9053109e08fc7a385c720ca4acc6fe4b8f80da3cb425b84c11e722ed47a5421588d2085479c4879858601b47968b8f109e093c7a3828b10f22e4c7a0487980be119443c905318552e4e8ef8f4b08c62e4a5c7c05f0f061e2c829874923162ba47a5845f0bf712d479c421580da3cb425b8e35259e37f410a8293896a3d2a10ac62b256901b6036821508ae36a210ac06d042a1124790421597d63082036cc210c6201b41788215186636a46048f39090617ec7908503259e3d1c15b8dfd0526087c4c6878320a60bf411f45fb9866) (ReplayFast.packedGroup 6 0x1a2c3428c631e9a04444a082410e49041e08180cb119621fc96e830711d904160b293fc8207032c465891f10fe083c18788d72132230465585a300121f0c488903b206e0b544c2937506b23b7a065c0cb07720c2c2f485e311da1a2c34281110421032e457830b061a23b446b8931126902d681d9037130a02b68958b9e812f1c7c48f409384524f6a02bc6d300ad024671b8c1b1bfd023e28484230fa9017e27685ab087e2f1202ec24728c1015e2ca8765208500de2fa94968067015c01b80331e6d00de1338d9f04b63b9402f8f0716fa015c78b40339e2e099c12d8d9f1dca3c1c23180370fa61d0c82991170df2001a018c063015a1cba003c0311e82001c7908461006200cc003805d091a01746d480071e4200c47a085f701221d0c3a490e7104e146c047409180ba36a401980311e82001c7908091096e10e421d8e3500b632745ef8e61034a06bc90e8e9c8123001c790805d1b5200c405a8f4080db2ebc0ff405d80623d040038f2101223bac97c803300ba3ce423c8f2d0122496c775405d80ba01b477f409180623d0402e8eff006602443118f2d08f2041a048c05d1dfe001c79080311e8217dc04886990d523d2c79c84b5012e001c79080311e8217dc4119091083613ec41090e7006611e4796853d008247d47a78e611d3a06f41fc811d21263b62048c0071e42010c18f4033806636a40188f41000e3c840488093016b238c796409181223ce40038f21006636a401b80311e821d14848923521c237f47a386a924c23bfa049c0911e72001c79080331b5200dc0188f41035a38d4260839c81233c440038f21006636a40188f410122209c2e78f2d0e9212dc71a805b0cf102460038f2100623d042fb915b011f192c79680311e82187c149403380623d040478f2d0c4600cc77580071e42096476c8f11012227bc85e8b8881233a7403580311e82001c6468f20811f017477f80331dd600c47a080071e42096476c808f1bfa1a6449385fa811f001c79080331dd6096476c8f110e72398402e8eff178e2f9c039808f037a4bd2047c0071e42096476c8f1126263d3c29c84f300623d0434c8f4b0d42204c7a3405d811e00ce0198ed904c63bfc02e8f2d012248c471a409180623d040198ed904c63bfc34c8f4b00da12ec79c406d8062307a02ec0331db2098c77f8031171e3d02019c0311e820174411803280bb001c790804300623d0485b878d051601742ea8f4680bb00c47a080071e42010c85b878d212219bc20c4033800e4a14790403180ba36a401880331dd5017678880311dd6001c790803700ba149c0368ed900623bac0038f21006e02d471a80911d3a329c171409180623bac02f80071e4200dc05a808501223cb408484b5020a024c3a187511e7238d40368ed900fe032c73082a70b8e17f440e8f471dfe0a948ef40cb841a00c47758053023a00b413280ab1dfe0b0c1cf40b581223cb40368ed900623bac2608f4b114a0b8a048c06d1db208340188eeb00be001c7908037101630148d28e9d057e0d3c04887e30e9602d404a80931cc20694029811d019621b43d640cb80da3b6471a810305c50246018809080db00c4775805f000e3c8401b860500ba1f3473080cb0e8a1d0c84890b721ce093c11092c505160c94194806d1e72043c25b910f1e59043e7a786090516001c7908c15103e439c82980311dd61814103840318d238d408490811e8e0a3433584b51e5a18c4602910d209e0b2c27587bf0d6904267758f4b05124af2036c0071e4200c4775806d1dfe017c01b81a70c4237f47a3804d23be10dc7a592bb1c69032e0188eeb000e3c8402e80370fa5017600384631e4100c60038f2104c236a423180311cc2001c790825b1db218141308da91e22097c77f820f01963cb403089191bfa01743a290b7021101760038f21006e2ba402e82568213001c790825b1db2097c77f82611b5200dc4278c2d049d032e0038f2104c236a401b8f1104be3bfc12d8ed901961d1485b884f049e4b147a3828b1e9e1bf48ef8f530d363d2a065c0311cc2001c79082611b5200dc788825f1dfe096c76c820f15d2017471a8e9d096e2c3479c89271bf900c60038f2104c236a401b8f1104be3bfc12d8ed90366255c3c58749262e38d405a8f2d096e3ce4018845f168902d6226841680633ce46d4810f04be3bfa003c0071b5200c47a080b504c23baa05ac0311e82001c6d4803384d2099c77f806d1db100c60198ed9000e36a4148847f1e7200c479680b51042439c3cc8e3501963bac12e86a91dfd02d60198ed90bf20a442228031012f456c796403380660cec148844500623cb4311809717aa3a7204bc0071b52025c12c8eea812f001c6d48291006604740de80971e9e17d4038844500621e3c79640978a22424a018c0071b52211423a8214800f025c7a081091db2001c02b8f2c800f00cc04b8f4102123b647888c6b00aa0a3c74e825b1dd604740dc820d18da115c1518e3500ee2c3400c8dfd016a00c400390f10e86147c82991a5069e068c0fc850925bd0a8e0848ed9012e3d0412d8eeb08ae3c440dc82e30fba040c9848796851f025c7a081091db23c441478f2d0d6e096c775428f812e3d0414781098066025c7a0805525963cb44358f4f1e22180c01a87d7065a4bb204bc1091dd60b7479680971db20d9c35d40978212)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf6c11c46cf87c203b40fd46bd8f8602b612280ac8c4b0f7c94441ad835a474a306c72505a10cee1dc83db067517ee251894a8bd31c7c1f6452b880a3c92251c6cf0bf617a40e4858d0d7a150c2cf85030fee128c367860d117614ac0b286250a8a242c9a3888e8d7b17ec2cf86cf0bd216340e485030ef21b4c3b586bd0946183436a8cf5286e242c9c088f88dab17ec2a186ce8bd31b542fd85e90946100c203893711624c7419480b9118612940e586d30fd51b5635e8583269517ee2fd89448bd3128c39185e88da71024203859f10011b3e2518561127d1a7e07189bc8bf717ec251463d8e462f222fdc4030c1a17ec34f87231e464dfc04484271e86012c2368daa8bf7169438c8bc90bd2220438c89370c1a100c203863d17ee2f2c06e937f0bf61b4c06084a50fe61d7c3ba811326d21b3c44d46d3915222b42a888868c7b100c20484070bf622c446181c90182168c31e46cf8d9e0234431813110f91b3e454813112491af639184a3894624822fdc5fb11611aee2d291888d6f14945cf46b583f2490a355c0590b01128e25189368d5310a44514647899e43721cfc3bf205203341f980cf073d162e213842500225362251c6470d5218342c985a711f6240c1d485bd09460f1c38e860d0d521aac2c981cd0b4e01642d181cb0812101c25b84b511020c1496e83ef11de1f0c81d9037100226145cf858b02ca1b7c49f94870f66251483c92e712251aae38e85a7078e183447d890311020ea418283ef0f8640ec81b93bd130a2e7c2bb8525179e2512354c403080a3c5438e84a30806183449684d311024b74477830526c61aa4355889b011a366a355c4030c1a24b41e393a11e2e366c48184b7096a11b41d48f1907de1bec3e182d91e060b5448946a9880601d435481a70baa23643378f1a8d5318340548045008e4702352c04b00ea02a234fc60d125919e609e817e894719e445888c30d3e128c2c5893f0ab6183449684d30b26101435288d9077e40a406690a5174e0fcc8948881035a226c1478071011a01fc6ce46a5a13223bc350c66f16951a7e461867911621fac3f990370f421a7c46c866f213223bc44288808d3f164c1df9029019a0fcc067839f073a23bc1e0871d0d0a4ac438889450dbe07e44a3828e8947183449684d30806101c25184a50cde02e481488d88d3b1024203859f0f762e6a33cc6791101191e49b860d116224b4269864711011a5e18292288c1b139430646198b260efc81483cb07e518363068619118648b445846199102186449b867989b6191a335c315249d196e2b3944c8c33139430c46478806101c8fc858f16b518f640184a48c4b102420286e70a51188e2f680dd03e631cc3bf86df10b6501c272862188724744980461f85f248a2306c88129de164c45884e50c1a186689c89208c1b072c20484070b4617ec2b1877523f224da2fdc58f126d17be2c894ee8bdb10e45d445e9899e170a2f1c5ad26b50bbe1da910885b309141ee918f05b20bba2edc24b1395173e1e48279075621922e3c3dd048a0b9c1cc9192858f40ec81b82c68a7b030487980e305fa41ba293c4730a37423c446400980be16540e684390011144602f85ab0b2a0734276853522de00262208059227a125424b80088a07101c20487b889bb0f749d3423b9e063c242258f0482ef01ec82e40e9a9a64d02034ce1316a1002e1a881b100d20b0c11d87910f261e5485b8753069a3a2c127817724f6002c17f80e882b70134857815a897f0c1c5af44bd8b520a4c0ff42338c9e0894817823313ba0a0436a817288ff0f2443344738b0e0082238c3ab11150566016815902be0334a39446b877e07a222fc39120ed10de38d843589c60dfa211ce510833106421189d1026e27f2211c12f0266292a20cca3313d604c457944178cb6509a1fcc04500de447c0d392f484770b0c032823a87d70cc4367822080af183c32e81728013002402b43cb80122c3204ec00901390e7e0048bb6873b00245ac436780121e9219dc00917090ca60048b78864b00243bb40198012006218fc009135d0b8e004894c8133002404c42df801224f216ec00912450b2e0048908854f002448242a5801223da151c0090da50a4e00488f282ff00240bf4291801223c2147c00911c90a3600488de8513002446d425780122312120c009079508e600488a0842b002444f4213801221b2076c00901d908460048852841f0024424420d80121bb20fcc0090f0106ce0048766835b00243b241a780121ffa0b9c0090bdd00b6004802c822301a48d3410f83c607941c380cb8aca07fa04bc1ab036e3a9a014c501007e08e200fc3a91115005e1e99048801300240658c31002e232c00f40258b26437200bc0cb18621372004c0cb0012231c26e4009915e025c48f8009004a005c014810f02b2240416f80cb10be393a087c3ad05be0fbc3e2876d021e0eec0b9410f8196007a04bc8cd012d00960878025123d043e04b891f0196083c106826d0426007c3a78ec71dde22dc77e8c3f065a2402004c10f00120f2406584dd079e241a004c0cb09ba00241e48872821f043c1e4891e821f032c1e0907a8213157481e9018820f161c1e6402587d64e84012410387a621a204bc097129102b681b903b0b4602b40f840cb819617a42f185db0bda084c4658103020e23040e7909911da) (ReplayFast.packedGroup 6 0x7721a3cb431392138c59d8587068e1efc54287bb16d62b923dfc9c916764a0c1a3cb430b0e138c5968721068e2a145e9859d28fe0ea45e080e31606203440b8ae50f960fc416a8b1b07ba0b821a3c3470f77161c08147b380e2068a02ec1a7060e01723c6c86b03851e162c98773077e069c1f9801b0cf11dde0a781c08ee70efca36474f87b608e40a391bc824f03342b3817f0522049a397c7350f49101618384048de31bf41a445c18aca34c2107c147019e27b2015c02b165a1c74107402b80560bc49a1820e8057083c38c8b3b140e00ac4e4872f150a170457286f114ae163c5338abb0e9e4eda378c3d9041e1c641dc908a8b83038c37887790efa1db43ad85a70f66164c98e85c10172133c3b2472fa1322cec015832914ae083c572872f12622aea397c3db0e324252107c9c90eee2cb41828777165a083c54283c7140e272433a85a302122c6c3978abb0f4e1f0c81d9037052e26149c78b9f01ba059433e875f8dbe1dca397ca070b460424397420f940e27243bb8b2d167600ac0e7820f05fe0be455d8ae502aa295c1e4858f17da23841b98b0304222c6a107c9c90056281c59d8777165a0d1c1078a570f0a1d7c55d47858b260efc81484bd01722c6c80c87c70eb61e14a778b348eef2724015878d0eee19d23dcc0d70baa2fe23bbcb3b0f722aec33787768f731c8c1fe47b394ae030443d8787167e2d2459a478d940e00ac194878d14ad0e7e38490d482ab164c1cf403182aa00c22f3c1550bcd04ee0aa813a801f0554007473782aa1cda006c15500191e960aa88048f3305548d945d182aa17423cbc155209d1cd60aa8734852709fc1494793877e12f23c7c08d25911e362d48723169a4cbc0ae8e63025e04c457e4787811a513a3c2c08d27c91e060d78e9e8eef1c8c1fe941a8ecf0c3464f4765a0de0a5a3a8d2e310324702080c3bd097900ae5a1802b020227243a88b2c8ec3125c9ae475f8cde030c43047518e42138c3af8ae507c203e43b08abb0ea2533c33e90a68ec30c14238c4e30ea211c23afc84b0ea3161c59d474585fe11c234ec305111500ae5a189c9020200ac1a3d09915c900ae27183d3005616242c285af14ae0cec59f410196862a142ce869d165a281c4e481010e3e1c946378c71060a042458d87450f7a2c0c1a38b3a8e8b2cb41e385b315751cbea228b1a82031cbc4e440ff913a040407f810d28fd1cbe5428b2d15ca1c7c5ba903b0e5d1a765a18a0713921a741ec875106121d123a8c9c90d3a2a143a883b915760c0c1859349033a314458d475193921d4452b85890ea7138c5b547518b3a272421bca57086e2aea3a7c76b20763f5c3488b1a8d3b1a744e4474584fa1c6c5428fd30e5f20342398b3a8d3b1c6c33aca8525ba2b92310c3e117ba07fc0bc80ec897b164c75283f3009a0f7c25e80af23b9032e9919061271605242b380cd0522032c1c8812702fd187e1e482fb205a320a2fdc3d5039640ec81b83570f6d178e18a91928ac720345e0440998462f02203c58f07aa226460094c8880b0efc11293db04fa4dcc835814906920d0c1c883170632183c7ac88151071100e0b2867486fb100c0b9415582aa101c20485fb0b12166c2f18563279a203c2da84cf10aa101449f837d0a8215344a2835d1259158e30f84058ac61dd40aa85fb0b12076c09484050c42230a202c4050e5e05542fd85890bc607245e581c1128a060434e89128c43158c3ba81550bf616240ed8129080a102420393cd0ef222d230fc40502aa0ec41d9890311b2089494c4405913617ec0aa85890a9e158c3ba8c430e5e18841ea83cf0c3e22fc3a288ff121e0654202461f82aa17ec2c485630eea0df40ed81290e5e1d3c30f89028e9f0f3c48946218bf6154c49685fb0a9225140aa85fb0b12178c2048407279a203c2cd85b5099e1882397c5fb0b36178c0aa85890812101c9e6880f0b6a1cbc2fd859b0bc605542c48409080e4f3440785b50ac61dd43e283ad079253241f7810d1101187e36d8c108bc71c6c2fd456382aa17ec2c481c90812101c2cd856289471bbc375817285a713b416944058de619d2201c4f31ab9083e1e2861e83fb13d401641558946100c4a5407b83be05540fe83cb041e01ec2f142038b5a07e41014337a0d20cda201c8b1080610123a2c74f0a9e1d123a7c8950a9224ea2d9c6bd29d914ae26885b48a070a7c65f4405927e16142a7854d0a82226c49689450a56133c2cd84390e361014281880f0b6910162518405039634bc4618bcb0e4914ae2cd8409080a101c21c8b4712260f3c295835d10aa313c3dc452b8b6614aa3a6c4412899100e3a688c30806226c2a98549125a251438d93b88e9b1d344a285491136100e5f889210e3e4ebc05c859b1102100c49b474d828a24b42a9889b03ce0e1c9df474b8a2200248b8944c8807100c203858709b2129461385b48e8b150444b41538c2a431c0a986dc8e7302bc0df91f7008a00b2310c85506bb1c4c38a86df0cfa18820f2c31306b905162d68bfb09da16540e6814520860fcc28a81e50dae0e1c1c7841f158e07fc05881f8828b16b4276814502aa07f465181f9005a10f42f141fd8b5a13b42ca81cd03fa411457a81f9072e47c2397c87509b2246a253c189094d1c9e36f85108ddb4c8c10946d5830605240e0414389ea06340a192488da7)) (q (ReplayFast.packedGroup 6 0x3a7c08d81ab00d610cc3ef834d02ea1d54361409181b216c42cb880308721c947978c6f18e216aca2984450a3e0244147819909ea14d42c08495094619342f884311e8502465f9807700e20242147d099051e138c3e640418b921acc0208f5128c63c8a411c81d10431c94731480381b205742d887251006398a40fcc07009608ea40ec94f138d200e20c854d0aa6280a2f4c5f716c110de2ce947c881b514c32883211005079613892df091103660f280d9086e10340fe8982887b0f24406881705aa1f2c2f4443780f6079406c840d938e0d8e2a689be83d7271420a89be83cb079406c843703d626e41e4898313520ea41b183ed06de10f44d843638b360d8c3e141eb83ca036420681eb0b3652b436f848710b61f042da84cf130631cc2f6c0dd0bd910360f280d9295a103221ec439168d103606c897b081a1b7c0f5d1a928ba07aa206c59b18e62e7c06e885b081a17b221bc43703cb20745028ba70b2a03641df881f22520fcc0ac843d0a22166c50284ed0de616ac0fe897b12f225dc1e4836f03c9207e0a2881d81b220564ae854f138d202e4058c7683d70efc0a48a2b03d5204e2b392a490174d9c1c1480589da5132401d1110c990d2e643834a9003444433847ff805e4b52238c68b105211c23fbc3c907a62b123f5c54d15b507e606681f88fc7084c27a91d728991946867804709111936326865102e51f7621f86ef0a751f5e279853883f3033c0fc47d589be52a23e9c569016d1f4613e83070f5111c614082ba851f0a3c23847a9877e49d23a5c56f28991c9e0c492a68ddb10e45a945138752144a004c4ed001251322fbc1870dd917862d5859b0b62533ca3f85b5101a19f406e8bcf0aee50a20f5c1eb042f033410b41538b562b4c56a80210a9a20342fb8ad081b3054c06c81fd89da1d2a06cc15301b21c9c3d4932328f607f42f0854f1671178626c802128fe2034071903b1fae153c57185e3162d07f6a3d8a010b56167426c802128fe203407189e70bc22f3c078844103f91ea63cb85ab07aa1d545e787c3101a2d94239854f15f11e5e1df856709ea11ac1f980cf02bd1d563aa84d914011d56a3d859d0b6a203450185e1087215344ff472782a61d54a4287970efe216c3938b9e8f2f0a5c06e8797099e137c26c85ed163d1e5e2ce85b505a620323aac0d902a61b0e3d4880d207626145ba8ad913f605aca228b0e8beb01d436140d982a603641df81e70c8616742fa8b3915f615341d48b3108722d1c2f08b150f86144a2fac3bf03ce51ec3b9859d09b20084a3f880d01ba40ec2f0901d02ca1b1c0e280750c8a1d8401640d982a60efc0f385f5052e0374a3d83d5164e2cac26c80210a9a16ac3b4880d164619f406c8bce8bef10e45e78577277917d681d880d08e62c9a0a9c5f50f2e054c2fb8bfb0eaa0f242cd948910cd17de4ed854f150117d653b81538b62147c2d6807b09c61c9479d84e7088a10e4a298f2f0caa3d0c21885f70bea3c8c0a98f508f9b51ec425909913c6153c56a45d184fa0c1c159447193e2153c580428fa8f60a3c2388b38851f0a3c2a78a0088e30ea41e484d90042222c40b82f90f9617644f2428f87520f2426c80211116205c17c87cb0bb2279a0a1c5ad028611c414785d107264cdc32247a988e62c942a789f68f4316142c38a7a8f2f190c21b879714ee29fc26c85870042205c3e58a6b07921da433e83a90bd20dbc83e8a6e8f2f29dc53f84d90b0e29a417c888b0eab0ea45354741830e4d82397c4410a751bb60be802c8d8f05f409e81c08c874c8c32146758c8a0e92325c02d013a4e8a321c14914564e2c313c0cd005a061c0e045eb85660adc303932880f70efc2ca846b00f60fca2e8c76103f111c60a186ec886f1dcc1c2d3bf07224f040c180ef02fe19e49cf4357877e17aa1a3c59d0e822dd219ac5a309b62322199cfed0e1a3fa214ec4d50ec908663cb882082730ea41e483ef0f8640dc5cf903b130a1f143d481390d8e086419a4217819e00b209cd037271e189c3718171042e174409c8736842f0ebc81b938f0c4e40ec37182d506ae05c4199821704321cba007c34d001d03ae07586830eaa192a092c3ab09c6161c061866f053a2f042af84a90fe61f2c3d08124853b0eac40788170ff61f2c092c125070253b2092c0c30cde0a72076c12509f100ae4e4802b01da0c0c55d40ed81da2724015852d05fa2b92076c02b13920c14596406d8c861bd202ec3e104fa0efc3b9805d0d9e03b4148935f208901760bc813d00d900ae4e4802b14ae017455d80bf0f722cea015c34700ba2aec01589c927422c0c21b832907722a141c287cd15c90e161ea85a303960ebc13c868501c60e1400b83130e3236c458d4437965a017455d83470b2627241e4871d29da1f143e394ef0fda1d6c39e8b3509c22cec33780c3081e10042328118868f2d0c02e89c90b3610dc1a389c900ba2aec5a1871b08e224cc57244718b36138c657866f16750d1e5a1805d157627242388b2c80bb0d1c02e83b70cea1f361ec93968ceb27241a3805d15ca19d4542943925b919d61db83db272d017659683470056272433a83c90e3a01743e68a5680bb1c741e493a102aa2c0c54283a907de1f0c81b938f0cfa017233acb2d068e00ac4e48ae50fa21c7433a47d1878a1e1452b871d0f9b1a5c59d47bf8762) (ReplayFast.packedGroup 6 0x37438c83b70b5610e465b8b610fba4d6c251856709ea048420694a505021f8c19283c1181a457c23f89db099e10da0fdc3b7061a147432a827300f24d2439740b1807a008406c86c1014a0edc18693490caa02c46c5912702a7174c93640b18042036401e94af087216aca2985b10d82029404f83b7061a4d2438c802f044a00140fd815307ee133c1c983c108e24eec0588bcd285107ee1db83db03f6063419086748d831954186857b84e609d613a85ab0872122496f84ed26b644d48b743f58af60fd228ec3f726920f6c3d642b98372367a01ec0210a5a008418680d9076e00f432982b904ce1474a358643a6560ada28ec03d0572099c32980210b62139c06c830d076e14740509127105219c432e8cbe8a3b139c36042b98b620084273830d01b20ae45e5851d2792347a28ec5b10042139c36842b98b620084273830d01b20edc15c83f71a3e0f6c9e442b9861a1b0201ec02109a216c427380d9295e0c3438c83b70dde2f2c32180dd279251a401e875521fe41ac15982b90a3a09644148671170e17941909111078210dc77a8ee51e6a0b145344755861a347a321c021061a16c426884e7076e1b441fb8ef51e624d2471583930eaa190c15a4755a176096478b8bdb1dc91b4618686d08e5f425c89b853a8ddf139c18692830d824f249778d1e8d831b44691864b97e64bd2321cd8b0c7324ac9364617836a39ea309c58714011786257858082a710e42d581528a07185c25140d981b21c6428844718a3a11c415c415391121784263920f0dde050e330868a81b3140c01083ff0b62008406c85030c720edc1fb839107264d2481893230286190c1128c3f02a61bdc3094639876e0fdc1c9906a8c2744fc03b872e8bc3159c21c8b6122de485c37987ac8aaf51a4a55815e8a3b0ae430982b281b30364288c50307fe0082281c30d00410366010852d01b1065e12881970a390fd62bc86c10749036601080d9076e44a42ca908d042e0024288807d00e21bec186827286c3161c57040d980420edc99c85ab06c2008457181cd076e036410786c70fd610e43259453019a09fc3b0832103d227b42b3856b16c245bc1d281bd0df6267c1fa827281b30d8427180d928f629a43cb859d0b6a203481d85ab00420edc2d8830d07ee0e4c1e087a9086e07c406e81650a6e110421c84e701521b420a9c5ab02a60ad484b892b08e3105c338440d89e61b04888817286c3138ca3d884a82b3425c37d863928e214ea0a9c26d04d61bec32a864f09ce4bbc0a980a9088247220a9c0cf22ee11c428140d980420f6c2d681ff03f227b41db9337179606340ac833b208a4f1c0e685b1061a011c1db8d1f09ce12dc2064067862604bc3bd404188da11846de40218e3600844dc925d02a613b401080d9295e138c0208a77086216742da8b61101a059481d8984808316b4271925d0082054c276851f278e10c479d8445087214d479780670fbe1f848588827088a13ec36d85570bc2120ca7f81b91b55054e3aa815324ba036484c802108620d842cd94a509c616d4407876d101a40ec401898502ca32dc36f873282a7008406c94a502a6265c4da859789ae212a0a9c0d9004252942cb8a7725ba054a2cbc02109c61f342cb925d03061bb4053878d238520565858b09082a2c1a401ca73141e275c5d08a708eab00844dc46c3829a46f2010c02124ba10c41b0c6ed238621ac80d40218082497401084ed0db6147c218844508720d8479780670fc2209c361402180422052361c6550bc33d444158f4288ff10e46a3441f89da14d403f91888043036401094af08fe52bc2f0440b862a30fa010d09901b2010401085b10e4a102c1d694af07921b6c2768305216a0fbc21881290f8a2d8428c876d031a064c20f94c90c8a00b410993f6881752bc271859b081616d223fc3ad0b3611fa010c021075a0f2436188170f96419a361c0210b12138c013440b901a40dc205402181b2529401085e189c6178450a402181b2008452a86c301b2426440690370b36121c36f8cb70306153c64189cc8d87036452a854d1499102e2058a3080430364a5280d90042294a316c2f91779186e27693d281ff162407f45f18ca64fb22e4c4d9068d165e591854d165510ce025922e86c310e47978445069e45bc5b08361233a3bb2020c04109da13ec06c851f24ba10c4222843922de2d8437985971e5e019c3ef90b10aae06948bb85c90cf6398a033c433221e43ac0338eed0c5238dc9408f4c8b931f7c8588557036e3c4a2cbc4ed22de1bcc5b08439088a017c27d851f175606340c990991e5e42ac776910f0fbe42c42ab8f13036e06e473194331b5510c62d8843088cb05948c24459875a25c2218c4d127b91086425899c869b212c4cc428f851e0d342258bfe869b3c9c2328d9c851f3c5478c84591b3505d6024861a812307449f0406b80964662020c06b008203640488b6109ea07140e080a302c1024603585ab24ba010406c85b118de31c4048852f218a05f421c85ab28a6125424b84a30c9a02742fb842109110246020806b014e1bb432a81c710d61c0a035c5b109ce134492e8f3a808303642d8815d104603642d8806b100610e40ae85ab0a3e1bcca298821000e0d3c222925d1e5e18b487587db0fbe42444038041107901ae06c85b1100610e43928f2f02ba398c222851f0122))) (q (q (ReplayFast.packedGroup 6 0xeec14945f393b6281c97389f48b9b4ec459c43eb8c060faa2aec55d146a04cc527455d825e04c457c455389c625fa2a4c9ab017e2a62254c129247508d61dd81cf07be0c549b69423068a4444883833d041a08d2249c3ab0863135c1c0c3010b990d461a88b8a843346442f9821886cf0a0c3e943618a822ada149c2250ba108d61498cca832f262c60c8968831f0f6c1868c3482cf00cc2a4802a82c71bcc1ee81cd077a0d9c18a9345254e065c8d58173031e0a349ff8235005a0d14141833c810f0f245b74033810e28040199099010e29fc043871b0f3503ae337830101d5021e0199099010d03ae1d5937b07020d82043c0eb010e276a02fc05f054503ae38d84d7010e00142ce85870b6216d440687df0baa1e5c7994087810e16c40b1808700660c2c9a1408789ae059c01989830b0e166c2da88110e7a1d6c40787ed0ff60afc21880c30cde0c0c14d81190f0e12a408a86ad0d6217e4043849301d510c60028a6082d30f24a76416789ae16742c385b5101a00cc2d887e102ce1c9421841678b0e16742da880d20760a5c06f9037130a059c0b48b9f0aba204439e875b101e1fb43fd851f0aa6030c337830308021ac414d8787108e081402187368aa7161c2ce85b5101a40ec2d887df0aba001429f85530d222a5a3f0c5870b3a16d440685b10fbe00142ea8bf51e651f7e3d484e688631ea421847d387ba44223e6c95f018e25ca2a7c9670186286a247c4d716d50d8660c80c727e100ce38d803283fb0f4c4f94033891e2b841b080330b5652bc0fe833b28f500ce2478a01091e154c2a781030b3618e421089bb138209e442582f7002e017c26780dd00651e6e2a9854f16724ee4598448f89ae161c3cd87cd0fa6030c4f383030cde154c56d847310221cf42d58439091e1ab23e9c79b13411f363cd800515151eb606194b68f5310e4082479b8b0e212a162cef51e6a0b1477247978cde27823c6c66f14c1145e3378a9e8a07140c29a4105a06e40ec2d593bd130a2e7c2bb8104891f19f424743618a2e1c841b046798e3e535230fc71d0c3d0fe61fc917a88ff051c33c435188fe0d42330c3bf0cc11dee0e6945080cf0ec4033433d867a1ffa177c3d705dd058e38d81628d4b0014015447588ea1a9225fc27d097d0d9e1ee83668ec316aca434755878e21da120c2b104811d1e2c88a908da3169c5bf436186c2145c002830f0da21b6692e8f008da30c14a46436189ae0d8231cc005131d165e1d68a5289330dcc24c45178a2e0d8229fc3d5087216ac81d903703e607c406e8165237e483c33e929d0a7d145e27184d7136907f6a4494af03fa51ea238c11b00610d862cb800508e20d844d08745151511c62cb800508e252b4a1785171325165e56c94851095155e063898a8a230f14288451785e6222a288c2f30f4d13165148513144d12661d69434892b04c4576448f901e123c408447f85fe0be45454471800a49742388351061e1c6c78044718e36001492e83051a151086342899a86a30bf41818a88869b41141c987d315e90b0e9a286d902e50a1e24c8286804f1f243e08026804309b4139804901510016010852d0009029684b80a5289909d602480470e8e4dba0a1c04b218d041e2c38596814b425ca5c40798e16503a002c0050a2101ce9c88982800b008418683b726920012019c43924e6050a002c76100420c341db8073000a01e49868639215500163b0807300420c3400283b7006601bc87f913f0eaa41ac08380a708721eb446894c70aae4b7c05284cf0a761bdc4868420814b10e42d580a4820f008418680730ec201bc1db875504ce16ac2d884e7014a13442d884e7098218fa019c021061a09ac139879f0065029618683b7261a11fc8ae403384521d8403994ab000a16c427384d1085252b41a68033049901ce010830d0b6209d408390970f3609641308fd900e6362c16180a50e5216ac263931f285248242be8c2885871e6c84b85b11505041e13a8107014e1d8438c8021061a0edc1fb839307820b0c26780050b3610e42d58021076e52b423885b5101a40ec81b86d102ca4c540cc81f122522542161c4390929041e3b0871900420c3400285b109ce134408342b5a1762eb415a41079c563bd47838ee5058626541a8810684eb00841868517098a056413a44c580420c343cf8516828710e42d591bf098a483c0a145178b56008418683b70b62139c26883f718aa1deca499217241e145c263477b89ce09ac13980330929041e4cd8975020e26523b0d28300411d5674a913f05651d2e1408d608e6b038406f87348ddf0cb473b46d18a761d2c36f867d19a11b06303943c8ceb4b7c58c4661a252085a31fcef51e621a6479a4617844e4ada2bdc2250e8e41aa28ec4ed0a6e1474054427f84fe02da29bc04b008e145228ec07100ea4d6a28bc6610c7d140e89a8536898b10e490b44958b56131c26291d1092a376223fc92b23d5103637b8516833345dc5f98198864316ac0ff818d042500160028510834306843834199a15e06620fdc5670aca2f120d0c4850162122a06cc7050a061c1a058c04b29c9027ea8486171b710016010852d000900f60d08d81036e3662002c03d004200141868655014e15ea002c021061a00f406c83b701624d2401081fb014a027c1db830d0a3a0c3432a872f04da00141148225005e) (ReplayFast.packedGroup 6 0x1d1426784df0a7e292243fc8790b3a10d243cc879213221f650a84e30b360dfa43dc6f30e4d21e684c8a6090ef2614018829690eb1624512486181ae13da3d6c7ad2932297a425c31526f20d9c24845f380ee50521b3c1d306cd158e19f9226832f065c4da454981821522210c9b108420dfc54f42e18ac6059c17083231096299c5bd456385c20c8c42585b12062158c108872518dd158e0b382e1000a21842f942e190c20b840b38b7b10e6166430989db13c227ec50083ab06020f1c26b84aa85c31c6c430887310ea1664191884b07b2059c50082e10ac521d60b389da85c340ec67a82e113e921ce0b38033140d21b652b8cf5147d0a368d5828c90d30e641c5942286b708ac1ad4865876616240ed4863876a4e12430c3232132212a427c5d70ba61bd2425c47902ce041c50046398b12274a2f6c4e312b911969738b168843138c4d842f788f20bdc0838b3a85ef0bdc083847885ef1c6c019884f08f2013c23294af0b3a0d1c210863904f20bdc4258017099e17b4268485fa94a0d1c4e34853868e25c2232c0050b6241840a485692716434ca14867d08ca0702427c04f14fd211e0818982908b1f243e08473130520f629f87c2905f02bc01645538b6a2f042a947b3a936187a38fc6530e050d1e27183468cf3138c4c044799586100e417804f0cf211e438f858914d21a944d084e30e360f542cd92e716ce16d436f880d2076100a38fc4790e3e1504352471f94622fc4571447994d211e4545871b0b3a10245704403930a100c567447994621674830814917e215942b48ae10baa2b8c545871b0cde135c5e0854d1e66203456d93bd08f2071a0a8c15120362fba361c165196d19e6417804f0cf20eec00286c302a21b6ca2c936d062e07043d9905a8d8719e400294dc8cf3013c53489a115b22a2c1d582ff0e3e2f4c57042d58b3a40ec16a901d03e64f7c19c8171007200c2065c3510cf1013e065804f107a2b0c3618ad8907b20bc027c04f13522114423804f0e9e20f451c4849818202fc5474847809e032c5784845809e20c241bc3db18691b5617b8836809f013c361804f01961b544dc883d8b12040a36ac6d50d871b0c36946d5948e1b5401583bd03ce1504595404f819620f4027884382ce27ea027c16713a600cc1ed8c35076a16bc9f481ff266e03bc15289ed009e49dc55a483d82ce1624081884b09ae256a41cc4df06fd20de2cd86850cde4e22418c16713e120be0b389e69057166c30f47fb82ce274a3ddc16714010c66a528a4f0632288a36cc04522a50c6626c8744846b162438f8086819708d406589a915861eec57d40cb8db21a9400283bb01960c623d1c7210b120eb443343198b320f942d8872507920c64a5287a313421fec4b847a38e42138c43385b5075a203486f8a308db30f941a8830f0e421b6218cc6db28b24d5c3838701063250c23c3cb9b135919e61878bbe8cd71c7c28887450f8613642a0832fa06e2e6c589423582ce1c7c4ae89f113ce0f14197866b29762fec36d89d3046a16245b789e0865f257450080330c2613643c3867885db39cc195832f1eaa0bb47de429b82f61e8a020c82b00820a6a415c45b08ce11a46df48279b4606d472d48239c8a06bc6c048219b9a11546e2480380fe066a3ffc1b51b291fee1d6861e873b52741ce44f18b1e238218dc31b028213c20fec1fd10a91fae10681728fc3193c0b94203892e080a340c3c920a119a6189836f225919662699196892304fc0a6802c84f71244340866904f619623dbd0351955082e104820b0f6d1e5e27287968fbf164c9cd479d8d0a10547f44797887213262e2916a846308c4016417782ee13223c3c9f50dce281a3b2c5a9266908361ee8245041a2bba163c3c90ed61db4163915485070e2c1418d348b9f0bcc1b783130b9d1d7e68393748bcf030c33785e70f391a9e353869b287d1a9e77d86a71e7d179e2ad883088d70c041828952888312b4298439da5be0aea16fcef708c23bc214dcfe508c63732082c9cf13f204dc4f440e1941203843918a0112ba0a6c2ea89e10f2e030c1ce89db020a0b7c4f3439d86524fca16fc3d926fa257414d89e10606280406187970baa035c1858e048537257450083fd13ce04144ed832917ee2d344e980dd13e203044de90211119041617e84db0b46038c29e876513a602e498e40e18f361e1c50089fb141225740708305020a276c25e83bf053504164ae830509b60f242d192dd13ce04144f08797018653b441a87650f8619f406e903b206e26145cf81650ebd04164ae92dd0fbd03864fa89fb1402257418280e113b6041414dc5d50f2e517c77c410592ba136c2c981cd077e055423583f313ce033c0668685073a0e5c0829037256200ac0fc87e3248504162c9846b019a02e418287570f8620bc08c81150a261abc04280dd13e21924921822505be01f413840e192ba0c1450084db13ea0f242d192e7005604144f087970186233c41a87650f861f14341867f01c2037c81d90370ff61fb44c28b9f053610040b886e30bcd04162d392dd13ce280426d89f5077e041413e83050eae1f0c417851313e20c1c112906b27b602e43338119081e02143248cc2820b04142208bcf09ea085c81447878f361e1a3efd44513cd11c64c28471052d1e6e38e89fa8f0f28044fd895d13a61cde1e486968527)) (q (ReplayFast.packedGroup 6 0x1f0c3bc876d203e04a407f8027130e144c4c48d3905e60e02104c1150176167400780dd078e07cc81d87c30ef21db480f8129038e03fc01385111352082428980a1136226840bd8214822b005c05d800f01ba009c11a8a5f14b625cc060888d09b21dc43ad8305022908d605d8017046a0b52179c547005505ee0bd831a8177003c06e802706ba16741e381f320761dfc3e1885b05e6258450c83a90a260fbc50d82f101762872179c3c70756233c28887a717b225944b182f106de259c05dd38f0cfa171a007c017004e003c0188589017629744c58aa3151a04962ce84d905e902ee00b800f0062035c53b859d137202fc1bf8ddb0faa029c7114087817600aa018ca47001f005c0138125001e03fc0188a5f0a4e296a018c589010d003e163859d024a003c4c782f31781003e1638125004e00c4180800e806303ac4d2400f878e16741d68589039222441f7800f0061049600b8971024a009c2018a1914420ea42c385c917a611cc50b82f10879100e1d582ff17a652bc20141259422282c17f81248807233c3e1903b203a40dc243853f0a4a00aa179c80d101e40ec3b6901d2446407a163c017130508263b59437138d0316406903b130a203c3b6858907662194a7380c5023640ec0e583d5041621da09ac1870e9904b61d4861e80631f0c3e28135025a40ec3b6901d03e653245b6803083bb005c53040e5a07640dc05dc6b71309003e10483ad0b120f1c2ce81cb0a220bcc16387c31122077481d9037041604d409680bb203a07cc389852501ca003c8f342098396173c1d6851304121f0a1e6c2450f3d0e160138a9486bb005c50a432f802e009c535431982c207442874185830a0f7414d802c85db0bb47c64311829616548b385150dae471217ac51b0b6909e64dc8421136107f60138aa30a4e2a32065c4e30b120eb434e4017802e16bc84c80cb07b61b4c99b801301420a9a0a0c6cf028207020d0c3a90805005e00b874f03fa005c0d0810f005506860d0909915c6013c013882504f22a9454d916105f2100a13cd47b0cd62caa0fec9c7034315040158017021f4f040c18385002a051c39c810e802f068400b81fd1796426402782790b36149c17a8aa515aa4f141bf83d30ed6133c26f903706ba2c8217ac235155d09e600b9099009e0ec40fe8bcb039206844ce8991136e0f4c28882790b9e1f1439889ad06220f7c46941fd802e068484c804f03fa00ac4128527156e4f14197876a83fb42640278017039206844ce89c903fa264200bc1a10b3625b4511831914860f6c84c8a2d04f20bd42d7904501ba1a1400b431983420c644b641a18b0a0f34232859b034250dc3b5876d206e203c2a085b50a9a133c84c802b1796060c255843906ba14ec37987f689572f2c5914465879a0f9484c804f026e0f241a88890879b11941e68bcb148d11962cd9099009e0f241d483e508ca28741f787c3206e1504015858509561534267835d149911961d4882b12c510865cd902b0a25100e1b7868083fb20944d681fd0f0d0f462718970877b0ef451f43cd8a8200aa1decb9b14ad0d8626b8a7e8147053405181c685ef203481b8b9b13e9068684c804e804f0bdc0d08323004e013ca4442f783420c8c013804f108e100a0d0c2e10342444c17b836107990bde191802705ee15040d08403156e264c34385c925ce2a621b0c32305c206840a4802705ee2fc40e3846502920ef464f826324ed0686a5781a106c20f36191802705ee100c1e88599079a14443e1903b206e07c42928486879b0c8c01382f70a8e147ca6d8b230db649748e140cb8b62032a1b0c323004e0bdc1b08541076a0c8c170831528b2009c42f840286c30c8c01382f70806166442992e7084106860d08323004e100c17b85990a3e0d842a385b10e4a1ecc2fd8aa10db6470a1b0c31506460b8401382f7076a51641b04381a03626320d0c323004e0e0417b402785c205440134169a95e14aa055c28502e5009e1e6909901561e845308027005616640b485410cf216d20b4c8170f9605a2013d099015616c41e68a6107ca1e849a287250342009c0b443cda13202ac83f8a76851b4b9c58740ab85c20f3414680ab0bc600ac32687330b0a1edc58b4733878e16742a083ab10ce271a326c0ab0e6511962a08464851b05241de81cd062a0f74146936c87034b9c54f40ab8bc60f942d893450e4a02aca3d83ab03420e02055c5e307ca16c41e6872510f602aa0d0c4cf0baa134421c82850c9a0682055c32305c228ac0a490270156133c26880a70caa4bc2055c59d0b6251fc2da880d207640740b2806303860284053809b0286139c0168fef1d0a02ac27f88d523c1178e1e6887f00560b84889859d20fe178c2a085b509c626da2f1c80d207633d42f18b0e90ff41fca5f89b90b3a16c427185b5101a40ec81b83d5130a1c545b39457052d21ee2c28ab68bf72a942a08aa685ab03ac4bf42098b1203fc1e382d5041217ea361c64d0e0510f6406843d207e286a1e6c6c3079a264a361c6c3079a42644c146c38d860f344b84879814e0712361c3cd0813167420489c4879b21e4a5286c3079a1cce1b0802a879b0b8443d8ab7153e138c2a683cd0e662ab40b294168d8721fc440887910fe5294170887b14aa28fc27187330a9a0f3436f86c314992206015854114a914fe46787c30b3a) (q (ReplayFast.packedGroup 6 0x40dc019801707ba16c41ea8437173e4e3c05a917f01ba1b7c33e825104a60c7414280ff05461b0a02ec01704fa00bc0b3871b0b3608342da880d07ba0174421403f805e059c04382e1013a27ec01f8830813b00bc0b3871b0b36021c10685b5101a005c1ee809d02ce1c6c10685b510221d6c00b87bb1406278418180c30a9a04644ff8085066d027601780170e3609f402ec309106e3f4c4ed402f810e027407880170e36002402e804f291200bc27183c90e362d9c3738a6e805f040c00b871b0012017413e83bf14d60734017410381e2013c00b871b00120174a44842114de138c1e480170e361da433e907c805f052493b802f0fa503c600b871b001201740818a76813b013c38d8087013a161c9738b15002e1c6ca228008813b013c38d92e70012005c078809d007e10145754107802e1c6c66c947f003e19f406e82ea81e3013c38d8009002e02742718b6b0519027602783d50e36166400b800904fa00142d883dd09c616d421b8b670ed2203406e86df0cfa40ec90d898504a2094c0b280f101fe0a6c0c2809d028e070a081c71b0a5a0022043c95d002e1c6c004805d1306013c38d92e7002e0734004852d010e26a410889b0810f1c6c00b800900ba260c027871b0012005ca228278809f1c6c3528008802f041c00b8087009e1c6c081852715c1040e08180171461040e0928102807f166c01f4103802e021c1a589e6802f0494096814f002e18e4081412d810e0d8c096414f92ba04b4043804f0da605e40a78011002616c415382e3009213442738ecf1e0e0cac72b412d8582005c2cd8087009e04b438d8087009e291c2938b268583005c4ae871b00121a94a66859b010e013c0bc89b904f225c49e1818102f60b0407a80ef0b6a06cc268809d03850b060e483a907a6203440788170eda1f2c9d483ef05820fb20bcc71b00121a942a089c6802f005c043834b02ce040a00bc0870e3616bc00b83db27d207fc99b80ef12ba05e4016820f0011005e043871b06ce1a9400b895c86cf021c027871b04f220944ae43638e364a0c004408786ce166c1b1808706fe5224081437f8e36049423c89d514ca161c293803f141a2fc453143678b361c6c04387a10aa6203481b871b190629a201fc3c9007d0d8e043898286c31dec0154087820e0d84570803300561c6c0438472807f0ea401f43618e364b72083c9a1020e2712118c3bb06ce212c18a927726f208c21aec9a915f647e451c434d942a1e8c4c1434b8e36049c004432794ee27ec56c8327164500ce38d8033000a00221a3ca3f111a2c5219bc30b0799049e093813d08fe0cdc00d8216824f1dcc11c8391077e078c09383f2866f16bc0a3813d08fe084c1a6432fa9162a8a188c36f06210c9e0468b808637408c3df42358a9208d2188c3a9283104160828495060304bc0998a4285eb0c449d742f3a132276a160c32707a60b0216dcbef06950b5627a85e8858f4b8c1ce427789b614f208ac3a9022908362f680e083bb175c1064169860a21c20b3c61301c104960d28166818b073c3f140738ca2057a01fc72110cd00c601f83ea801300c40ee8009002e2fc443a8073004e28945308993024a2a52039cab300630b1c06281dd00e610249e2876b277200c2062c00903ba2fc416380c500e64b7451893b900564b9c3488a3e818b00240ee8bf112e101ce03982c702d216744df84d106fd01ce163859d02d220e416381690b12167426885b5101a40dc00b8073018901a60348ece82d300240ee82c717e2009c51c83af17e225c42ce92dd14620f641858691147e09dc4068168858f005c16a859b058d0b5600481dd17e20d72163c4351305082604e904b005907761048ab70412077416380090b0a264c1a3893315150b1e0ee8209070a0b1c51285850b3a50dc3b6880f09c616d2163c96105b615344c641dd83ba082616a82f30412002416392dd12662b8a179c209002e2a0216ac209138d0b1e1048017138e2a042ce843514a9082616a82c704120bcc2ce858509c616d4406903b014e2e740e242f380120f5449989a10daa2712104c0170412002449982d5858e0b54179858505ea161416a859d00120b1c1e888530b6a28c4406903b0f521a4443642f5a76e1dac2a087a900550bce01382c705aa26a44b882dba86e15043b587a913910b5600b887d13050b1e00b854d058e00241dc858506c629e41a3939d15b50b1e00b854d14f216744df8435149908d62a78a3a841329fc2cd836117ca29a20cbcaeb25ce2c0a07fc4e7117100260048aa901fe17542d8866f0e4a3d2207fcb270013002407f802722c22acc1c28587078e16745e0880d102e40ec3e5901d03e6144c1f7816501ba065c17882db06a1065e433898881ff005c530800981fe065c00440ff801203fc00b832f108a14442898a6f03121bcc9d58a68801f052c276831123a5002600780ff0412005c53f89c5119e1f0c81d901d02ca0022104d47b002e03fc53f859d138a1d1446784cf107a13420fec3370229065e2c38492822b0f0ca0940ff81fe005c01581150176233a08ac3c908221f243e0847314fd03fe16383ab295a10c44e240bb81ca1f0a043c0e5101900c681d9037010d003e00780dd017600c400b8a770b1204540cb80ff03f90456a21876a81ff4edc0cb40bb841202ec08a859d001e03741e381f32076) (ReplayFast.packedGroup 6 0x10547e4836f094e26c207fc0051396037e013802b039a037c2ca805f0705037e0028037015a18341b687510baa2c9c59580f1027a2c8a056c07906da009c015800f0ea2043c01b80ad0baa29fc5408a790f1a04f2056c079004e00ac2d285930b7e00dc1b687190ea2037c1e39161156e2acc54a8aad082a0c1496e83ef15161f0c0568f0306de2a7a06fc027005601e42d285930b7e1c6446787c50fda0db401b80df16022bdc57d857f2345037e013802b00f216942c985bf0e32233c3e1836d006e45841e381cb04164374267812d05fe037c59c8b171666030c337836f01fd037e46787c3206e4e3c33f903b052e037c4c280630f8a1fb417f813916222c5428b91a2825b009c01580790b4a164c2df8719119e43743e3875b05fe00dc2ea84cf23722e1c042825904ba0a5408c4079800a183202fc07900bd04360028a8681ff0fc43e3875b0e7a046423686b0814b001455e4037804e00ac08186c70a5a083c5f8876724fe0c343a08723024a085c96f89ed211a4a4c2b38565105251d405286ed09ce00cc01b81bd1a3d00de27381c504ce04b407f863f021a38544378df71bd600dc6f141419c1a1184708412d825a43dc07f412da01e403434c8fb2824f00145738a87066a2cf2092c3bf0c8a085c1594103804e00ac05a8741034d03fe7778edd1d1a3bdc16f80371df903960028b3681970bec4d040bb875207f2013c02700fb4e840434027804e02ec9cc807d01960394013851f01fe2a5438e83c9213229ac46786bd032d03fe03e89a881cb02ec013815500fa29ac28f90a50b261c741b690dd032e016407240cb95e201f605d8027273202ec9b180bb0e32032c013851f00fa03fc84c81270ea2040c2ea8125025a2c4454f8b15162e19bc09ec4151e3504b618281a0824f052c9d7941d2382070401181a2820f16a4310407d8176069c04d80bb034e071403e807702ca03fc2c9802704fa1c64065830704e60b942f98649078219f408386470b3e1c5442b88590f5e1cf44048b69136104964d886691305041e85281039646150c59540ff86da02ea07bc3070f3d032e05d9363004e0f7405d85930a3e1c642cf80cb029642940f393af0382071c1418389074e02e4042917b06da0bd49c9856f21ba09145af867d099e0d9417886df0e1e216442e875b0f964fd408c89b881e32aa43378b26819702ec38c836d00b2009c05d80cb0b2643742d3851f01ca175414280f08197470475284f7028e04f406540f18176164c013828307ba147c0e6802301e2071c0a381df0f6a0e7c9a840f1808a1ed40ee92e881cb169c1ee8593039a0efc13e81a7073e0e9400e825101ee13e42f0845e819700b41c49378817702d44998026816b001430689ca80bb1c741e485b2804f02d49d08027158602d49a780cb016a164c9d0802700ba2ec43c29163152a1c642f38afa80bb032c05a93a1004e147c02e80e514d62bc405d8719032d017606580b52742009c5358af122c60172072d3a1034e40a43b980cd003a02e41048a6b15e22bec57b80e305f20a72065c0b52742009c4d440bb816a40a405c82f9078a164c2d080e3172a224a05ac027013b013c043c0050bb5013e0028b04807f00141254027804e00fc02793470652164c5d88785159e2b6438c83510341013e0028ae7007f00fc013804f268e0ca42c98bb10e3248b426780870f0a0be42cf81a1153e1a8458a40878b3e2324593866f024e2aa2027c03f004e013c00283e50c19013e0028b2f17e20f6c5a0937d0e32049c55e873f167900fe4d0803f0066164c0139347176226c417d8719034100fe0138033065226e2019c0051395009e01383a9079200cc4d08a69060a1c7405d83ee8067009c1d482fb006600fc2cf804f0e3a0684537904d034e29842f38a7e80bb1684027c67317c100fe01383a900660bec4c1871d034226c482681a713262b2c14c4033800a272c54385a1000a0b4438c8be0804f009c9a78005004e167c59e89cb150e2b9c168868505fa136c1ea80e30e3207d441a8b1d0ece511a013c01f14ee26e456c8b2701c60bf401390a5275e175418790d3155219bc71e402796560db42a18b22803f00145974017800a51da004c8251361001600b90990e36001401382e1002e40c400f804f0b3200cc0048a6f14ee0f3c1a640098e36001401382e1002e40c40198009009e4b9c14680cb136100ce00b871b000a009c13e9031077616c43928c6f18e21f4a004c01f142a1c6c002802705c2005c818801f0b62013c9738725228228fa002c005002e1c6c0048589007e166c4d484e3086a2a545b58032807f0024002803f01962bc201fc005135100ce84c8a6a8013001400f8a38800b001401f871b024a2804293895c800b00142c4871b0012005c0198309076e4a5402e85270ea629fa02ec017138a123c4c140338e3600cc29380cb164d00ce02785890e3626e44e28279002e0f741e4804f0b321c6c004827d003e135c083905f06990016002804f003e005c38d8a5312e211cc406880f206e03943b68b9b142a00cc1a340058e360024002801f110100fe00f87fa806706043bb8140805f0bc426e401f824a00bc00f808709c621cc2cd871b02ce0bdc2da401f805e0b8400b8167041a00cc66c88310cfa007c83e846a8067017401f802f002e0bcc2ea81670e36166c10685b5101a))))) (q (q (q (ReplayFast.packedGroup 6 0xeb438e82e085c72f2c00f42e1971a18b216fcb9b0d0a214216cceb3035e36da168c2d108d2119c2278dc685a3208423684571ff90b062b3929a855b0e1c90142a985523b5c3008eca855318143018f1e854b3f247ea849d1c150a7641181b50356361a14dc6fb22dd0a661548800845f15a492341f5902643720efc3c90ebd072e0ef822f03ea05bc0e542978e324cc20abcaaf02620012096c12d144a264c38e83c90d2e2aca096c0a5052e055c0964297a742278455d8545156d07963918b4c83c70f0c1b983e8826f139409b419189b651520c5c30b012a0644186830b269e062a0cfc0270fbe00aa0c5c18b0f722b820c8c30d06162a2a0c7cde1036e382a0c5c9a1021728c405f8a8a80e71e3453f401980320ca4019401980e600645e1832901f20252039c18f07b600645e1832100e6011c02289ec80e7006419483b9178634c42b382bf179600142d6833b0496175403984390caa140c0f240739b46023407240198056009c03994411a1e063c08583b90b5e250c00c81e2821701cc015802707b60ee40cf924b0b8207fa039c3db251200ac013818b032245e4015802703160644002832900e627b410b917b0496175441340738ece01cc1e5818b065217541258df91e6600cc0858da3008e084a039c191063e00ac013818b0652139c07784b7054a1954039401987b64fa400c81fe852b167c459428d8182163c26d831a85070bf45c0422d845a0df213cc38925ed09c6240804b085508de0db823684df42e410f400186a61acc41f86e900022102129cd811b464c9c6cd40e18a463c9a002c00501c1094600289d884970014a23423f800a2b0211bc0050ab108be00289de8453001459e4227800a2962110c0051385087e0028554841f0014566420d800a28f2104c005163907f60028b4083eb001455c41f3800a2d0a0f8c00514f9079e0028a6c83bf001454941dd800a2bfa0ebc0051411072e0028a9c834f00145584199800a29120cbc00514a106160028a36830300144b74179800a2b7a0b8c005145d059e0028ad6829f0ecc0eb414980be410a09bc5a30c4503c652380c1164d02be38e8b2080c7018c83e8307015e18cc360927101e102be031907d060e00bc05782af04520e2412283dd06ca18ec078c2850fd502be1838c1680c7018c047c3dd077e09f40e6839f060e41f412285f10511022e3c08daa80c7091403182ad060e12fca35826a80c70c1c83e84bf048a09f40578bf324fa447c9dd8325044e47ac303826e805f09f49999072801b29dc4dc84cf001a2cb40318b2300b22c9c045828d005e037404789fb004e291c06084bf029d023e1ea85a116e605b43bf918510b619f438986df05b100be4dc829718e61de43be877f0dbe1db43ad885b271e19f404789fb005e1e3a047c3dd1372009c523829b18322234554823115e1022e53b85a113722b6417e8277064e009c5234063800a1394597400d800a2cbc00684e5164500360028b2f0b4a29dc4dc844500b2023c0788a4702f200344fd808d00c616e4593858f01821544595851d169e35b43b0816502920662031c00513f62cbc9bf8180801b29dc0bc8445011e03c41ea85a3148e26e459380c1099e06149c78713001a05940f887790efa1db43f6875b111a4da4578812917de071c595808502ce1962006c0050dbe19fc34183d50b4626e459380c10b1e2cbc0d284450b4a147c48e853b231214e42178b2b09d210540cb8af1111a04dc3b587710ede40ec3f487f10fea26140f986590a0a018c336868d0d66003423787a502e2022c39a41978dbe1c9c16d8b0f1e060d5474841859372215442d876d0efe4da4911898482f329dc0788a47099e2b64593800513722cbc2c780c104ee1a7c2af87590eda1fb49b484a50252104c20a8b2b0b224f2a078c00513722cbc0a589fb011a023c2c984450b4a03c40bc81818aa22caa0bcc1cd00b2147c26784ed06c20b4c28e91ed095e1d5c6d28da302cf1a4c08c40f1800a2d74597408f800a26e4597808f1656059c523814b13f602342d28591088a14742ea80f11b45059e55489b903aa02fc0a7c0d70baa03c46fc408f800a26e4597855113f6052c0478a468297164c83080de811f2aa44dc858d276e02fc3b887f1164e03c432c401b8036125c047414984222bc470c8984827b109c971804b1aed04e6384870b02e503f61c39290819301d42214061a4fe14b49418060812b00145734061800a1c64a004035806e009c1ab814900560c5c9c587730c4d008e6cc8ec9006a3b7c13582710c62008c78180951c4a018422b90f4812b00147648d99188e312404a8f0708fa032425884b912fa00f40e380e0812b18c401a8453221e43d43ed810b216e37bc02880af184a3c2c2ff92d080c308fc07e8f07259e37ba011c631089a008c1c68c148047008c7128631045e11343028061006a1d0c3c187cf1272025412782210836030c14581331bde349c7284023889a181403080350272106c09e87430f0602548fd824f044206946f7828b0266008c728804d242904f62269258827318c41c640c99d923c2c2ff86311b3200d49678def293e087c5aa87830f160d3c87387490192115c74784cb221a47ec0d2803d0a3e08dc712412d8b26331a07fc027005603fc06f803713520db408789c5159617544df800f0ea2260c14c89c71342) (ReplayFast.packedGroup 6 0x6062a281fc82ff007c08640678f56019a0bac2c3045a0d120b4c12f017e393c16b8dec82b705040024159a65e05720a0c15d0079048e0918221018e0602091c0c3017e065a059c28b016625ac05f8a48821f008c02c40f981f21aa2082c62b2401008e38e89b88007007c00184c709ca4c7c2d684cd020a0044009802307be0f6c1f0838707220314002923d021e4cc48e882970dee03e4a1181c302ba00f497a815a821f3a940fc8d348007000c01181f7018a01368af80048007007c011879703ee04141ed83e1070e011c02a804d1d4a14eca26856726961c640878003051d043e00f944d0ace4d2c38c81c2820b041400f85ad099a125c35a4105804607dc10980e789ea5132011c0230642008c2d682030999025e04b8e47036239aa057c09d065e02fc5204023803e132484c801f004616b40ff91dd0f2e048c06280af01ce04142c98619052e17540c14105839e007c011879721320e2406281c3020a0eec0ae84191cba1a54347869b1cb2396c7278653053104161a8830f0baa3be43478efa81cf00641da83b702ba10642ea80d7020a377c05980e6820b035c5fa896b1bc102be0ac801f004616b4091838b018a00140828019076a0edc0ae85d51aa602bc025803c815f17540ae8005015e514c0b9865302ea0a3a057d453015e2fa2082c159003e008c1c785ad03fe4774258879702460314002817f117a012ca298105021e1b74057c609015e06dc40f410f87160b0c1dd9402820b031400f8797039e12c445e801125ea470402580050b5a05042dc85810a5e061438c808501ba1c0c13480051746157440e810f147205a4082410f86020c141ba810e8283031400f90990f2e22f400892f523821c1c025800504d20d6c5d1881d02823bc42248ef282ff004400f85ad0f2e048c0628005031a059c5eb803d00a605fc0ae418d818a00140c686fd007a0154147418da78e004484c81592156073c00f8023071e16b40ff91dd09620e2c1c485b90b02514c297871f02e619942ea8299055e09aa0acc1cf003e008c1c785ad03fe4774258815903f61604297864f0e05060e0e1861906a20c3c77c8171966219bc556415983f6048c00f87970ba610940e78023071e16b48ee84b10716031400281832896158c0c2412380460e3c00f81cf047e4774258916c81f3228c02a94f08047007c01191dc815f02bc73e84611d0502ce04e896a815f11542248e7e8047007c11d84e52606064c0c6819500460e841cc80c50b5a073c07780f9042612c4091823f0166059c05780f9018a267c002803d02ba410437c8868815f22f497a804b00920d0c1fd815b0386106472e80af0d2a243437c8e588167073c00f83a1096208fc0778123031a084c07c84e50326065406285ad0e3216e439185810a5e05c485581590ba617740a984250166070c147825d0419070e4df8b311646420c1e49229149905c6272839902e2139445e92f5009209340258723000a06140adc049009600142a881c3103e056c0db837106ea205472941c384d217ac2ea83510386078c6f6424d800e0d0c21184191caa467c726417187320934002825502ba10640b88e5504a6397212ac8690dfa4102129c6850e550936002803d00aa057414786fd284508fe2c8913c8477132400f422b85fa0c1456a4141860a0bf40a0420da5ea4a5a0f1c09d1671070e5fa881d1ce5008e01184c3003e139402c856b052d008e00f91dd0b5a07fc07781230046070c2e285b907f5070e00f91dd0b5a07fc077812300461c8c0c1c01f0b5a16fa091c5930c3234d2011c01f0992007c8ee85ad06421e5c99b93c72132073c1d280c5000a048c555853502ce0fd4a62802303060612000c62f00010616191818480472aaca628323000a008c0c2c03d00920d6c37e815a80472aac19e811f0e0605640114123839e007c2d681ff23ba12c41908797266e4f1c84c83a5018a048c29788ab0b021644a628323000a08ac0bf802306921be40adc15b1caa06dc782415b82b606dc7258e53192a39620adce511e1a3c0c78486292421008e002812902b6047c8ed826b061e0aec333818500463c120c2c1b904a6364c9898da682ff5314002817f0307476c126417f86921be411d81b71caa115472c41718ffe39320b3c7d90b7d05062a88ad4822b00f4002401f8066007c00c8078803f007c114409d8182030c512401f806603142d6809d278e001410482270762223406087710eda1d6c3e281e3003e4fa406e80f9137a0252087cd4b08b63e1207ac819084e012c0e140c591ce060c5e585ad278e4f049df810f038a070407780f5072e0f0409481b305ba011c0bf80c518f613d416a85830dbe513439684c102ce170ca3588190e321bec0a0817113420bec342871110ba1f2c4d88115135105c64d989b5132e26dc269879c82831c640b88185033203c45918b2709b605020ccc3ad05c1061656c83ad03b61db43e2906682e328c45238a3f05f228e41b783a90626045416787c282cf4f040c181c50382011c077817f09ea513426082dd01ea043c3ee93bf04aa4f1c4738bcb02ce06640c08171030a083417c836f07520c446228edf1e1a1f0c1648a7482cf4f040c181c105ba071402393bf072e03142c18129278e239c5e582e302ce08fc38e833885c700cc9e08183038a070402393bf072e03142c1812905c6)) (q (ReplayFast.packedGroup 6 0x26421c7c36118ee00dc2ea872302962fd44da89b703e703947cc41818b26169c0e6800505c600ac28e8081060201d48ed92f529e60e3c0b490c1012d05a60b4825505ee3eba0b4cf9505223e5a01bd3a1006d053e03a9241000a476c0c680a925ea0984a79809707120e1c8bb853306c902962c983610a761bec9984087816a053c4128019000a089c1ef804f810e013c01983f7076e02941818168829f060405a80330c3607cc00c82270316005c412800525620dfc42a876d029e0c340524181904a007c00281810055106e2a2802a87cf3e1c1f38fac88331064019841b083a0d24058811488371064019841b083b21ac39194f488374a7c20cd0bb006617bc96f4381870200ca15dc5d517ea083a14cc50b25b1070e15d860f053106fe0e181be86ff0dfc113441597e649f40cd441385b20b5c1658d971dee2fac77842e784d2098417342a59bce06c4705420f841e0a9416b8fde88233c6c1658f2888134304a7044059c4e0be46bf437d84d209841c5838705ce12ec1be44039f8a0be46db43af875e3faa1f8c693200e0b2c7fc43ef9f420b2c7d643ed870e4cf21f5d00305963fd21f4cf9905963e9a1f0c41d17650d8e1b183db85f20b6478a43d19e3e0be46d343cf9b320be478143cd9f520b2c7cd43c59f0a0b2c7c343c186fa4e12088c62f02210ee61dc8dbd05b23f6a1dcc2f9059637121d9cf990d1e3e6a1d7c2f91ba10eae38c85b90d550e961188b38873f0e7c6e482cb1b810e7e17c82d91fbd0a961078ff084233b3ca0880431b7905c6152821102e10e76512866f14a50e3652a812f070b2c040988a3887070b5c6ce437586ea36821c0c72327010c862b2856724410c2618f85b9064a0c82176cdf105ee37da16ac6f321a10b2618482d51e320b2479342d585da0b5478a437f825e04b2107c2f7059640020fec52d041d05fe0eb804f03fa082411383b10a8a4e1c0f9876b20763f5c0bf43099e4a3c5c1678f3086030c2417b830086fb0e1c8e743798e0e410c98888a286eb0bdc6cd43679ae60b2c6ba43639b3a0b2c6cd4361804e00aa1add0f71e6d0d6616b82cb1fe50cf619e816086af0bf456c434d8d8e00aa1a5c1b700090d1e02584290102174c0fd411182220d648da432186423c6219bc5a50b2216fc27694f10a2a185437b811511ba0cda1a1cd99035e3a3a19dc49d0942373a19cc49b1ae50cde21490570a6e045219ac593004e4cc4015432f89ca10e424240b387ba02ca194c81326610c9e50989810d2e29ea0cbc0d7032d06560ca8e9a86370c6c79382cb1e310c9617b82911e2d0c8612a8f30863f3c8c17b8f42863b012c0c9431b85ae0bdc78a43178096109c189c59111d10c467b082cb1eb902f62b480bc86133e5c1658fa486030b5c7c940e181c23a5a17fcf6b05963da217dc91500550176237805c85f3118c02e42f788c2017217ac4d500b90bce270805c85db117402e42eb88d20172171c54b00b90b862a1805c85b3115c02e42d788aa017216ac45100b90b46227805c859f112c02e42cb88920172164c44700b90abe236805c8523119c02e428f80320432078c0f1137103fe1f280fe820b019408242718c1609c213fc32305d909ee2c991c1008e2132135c7630cf5095622d805c84a714645f581c6849b08942ea420384060b6211dc72f04d508c62a8805c83bb38940ee8e370462389c02e84491c52116c71584b51c6208ec71986f90e1a001a11dc05d08c635fc2248e2904ce387c36284fd065a1c0441d8e1b04c206c42e58e2083bb08ec02e82311c4e116c71584491c52118c6bf84ad2482147c1338e1f17762ee437e8e331c4a13f419681dd0b7214c486080071c361acc0d886cd06f2087a0eec08703b908ee02e82311c4e116c71584491c52118c6bf82671c3e2eec5dc81fb002e38dc37e8e330d963892118cbeb045b182c40d811484431bac3eb41c38a46148475641bf9d5614947d541678b4a059a046c08d00b9065e2ea819700e637e2093c24b024d03be0778290834f069c0e14115838e04520b1c1bf02c5080e0dc820280830104246805c8433134c02e4211893e2ca2101c1b11b1908062bb84f504fe00b20fdc075095a08fc22140178e32005a0fbc48b05a201720b8c2a51c0e126c70440f3851e0172072c41500b902ce079823080bb017407283ff061a07dc05980d70baa05c46fc40e58e4603920fbc1f701c907e627691ec83ef4d8c391805d80ba2c8a0f1c2cb069104061e485d90f8640dc1ba85a311062e7c0f187548187156c30f405d83ee29344df8b3107ca03940a58005060a1c7402e84db14f207e458883df020212f48ee8af7077e03741ba8aad01861d720fcc9290e3a0f2480c87c30f8e40dc39e909915b61a1413d87110d5e1ab437286e3043107de38e83c9137e1a5c59841e382ca1b7c35d802a83bf0994a7a41c392ca027451a41a7909232ca0cbc7ad0f9a25fa0b1c29d000902f62b885be816702cc05e412d807e013a02ec3c7060a01740028197149a1c74914405d878e0c142d1871d25ba042434b8adb1622293402e8af707520dd43aa92ab03bd01760e6816304220174096419787ca037e0a5803f01bd06562918f2a832710a464d842680c30184019418d8b2647041f992f500de0802084c5a3021106167848f0d0d1a3c2a0c1c0d71bda048e04e8123034d) (q (ReplayFast.packedGroup 6 0xde61bc801687b3497c00b43b1a4c6005a1d1cb57002d0e7e3c98016871f1f7c00b43898f62005a13dc27b002d0406080801683f707ec00b40bd817a005a0b3c167002d0e0689980168327064c00b4025804a005a07cc0f9002d05660ac8016847f08fc00b418d831a005a0fac1f5002d0dfe2dd801686db1d9400b41e583ca005a09bc137002d0b061608016845f08bc00b4297852e005a083c107002d0cbe3cb801686071d4400b42b58c7a005a14fcbc9002d0a3e1fc8016851b2d2400b42739556005a132c747002d0966368801684a32f5c00b424b9146005a124d4f1002d091e99a8016848344e400b4229a662005a113d37f002d085e997801684134d2c00b41fda3ca005a0f4d187002d079e8e0801683af409400b41d5a2da005a0e5c42d002d06be86e8016835b448400b419f8cee005a0cec5a5002d060e2d3801682ff164400b41798b52005a0afc4e5002d055639180168257170c00b41258b7e005a091c5bd002d03de2dc801681e716dc00b40cf8b26005a01bc0170af215ac2b983a30afa00da047c01700b21c640954079895a474201bc5bf29de0eaa00ec6070c1e1c0a00cc01d0492091404780190dea179442783bf006e096462b4037802e00dc0028155048a067403c408f802e0074123808f048a00dc1df81550b26507c00b803700f20012066c533010d023e00b85a5048e0c1c3e88037077e164c0e6826104b202a42e893db024a13d48f68d1300c30cbc00b40198032018400b85a5003a091c1228037077e05542c9821709ea507c29c4019802e055400e8245006e06741238307077e09f42c98019000a0a7404780cd0caa033a066c017010e53bc5f34019803a091c1df826104b21c0c2e893db0c1e033433885e50032516a067d05d01e5023e15a886b180500be9b28016803b005c01780f70b4a00740478037077e05542c981e907e616fc06780792152450c20f86fb0245049e00b8593039a110207bc017006e00ac00e800501ee0b8a055c0ab26763642055c1b5035e3922049c4b5181d00be00b80370009007600b8037077e07342d387d1060e02aca8180a905d2007403a8689005e05e412081270126057c919902509de12bc1d5417984ce49c49ed40ab86da005a049c093015504b674785231e09049e00b83bf26c9048e1838272821b430490e40f38a760b4206ac71d14ed025617982191389021e24480f280f307c41474061a052005a027c8f5002d00cea778016803f4174008924c802f005c01940138026004402281ac803306b4022866101a9005e00f81d7009e01e40308227033e01e41138c3507b2006400b8126809f01e4030824b0baa075409193f2807f02341798118803f01e401f812d003e00ac00b810d02de021c104403f807e02541bf801f0056069400b81ed02da013c0c1817e809f05e41eb81a5012a013c113417f9d1a09ac7274179803e00ac00b92e70411025601f801f0056069400b801904ca05fc128819d012a3a3418182fd03964b9c0fe4095803e00640bf802b002e04b40b781e6803f007c0868079012a08a41eb817883074b740c54179844e06940bc804f85e2013a0bcc12d044e05e40c583f7076e060a0bcc1ed002e0afc071828d02f108a603c817f84ca327a04ac079002e00fc0d28095044e04b40bf83b105a61dac48b8228812b005c96e8933012909960cf829f04ca0d3600282d185c600aa132c7df04c90a7e1b68264851f361c0d88342833f067c132c18b051e005c96e41f1810a06e41a1417983e24b740bc421d9bf63cdc24e8f1e828718440a140cb860a032a0f9c71d164d05ee7d982551f3902d605a818901ea05ec276943b26fe53dc8b685910e9a1c6425680590a62074c01681b30a6e41c207ac0b51a7246e4050818901ea16ac0d2834f168e2e1c3798c7b06424cc40f987dd27560964130829f03ea1c8c38184b5043a058486c832305860e4c33285d505160b447848f1904ca3b42168c2f7015b3c0c7658377219a02b2132d2bf049d08760818351004d02d605a821d07ae0fdc1c488d2843b46e40f9c25d170d060617582d104aa36ea033c0330ac2019a0a7c723076a1b6c18a8cd50e0e09941a2406780ce26c40c080330e4608740a7926f276a2fd40f98129038e02c41a641f3843a00cc391926f17ea06040a793b503aa07cc435834d83aa035c4e28033138e031c7078b5701c908760c081d502ba20740f9c0330e4636c41db80d717ea17540638de083030e044d8806780661c8c60e89c700ce00cc4e291e508320c345fa85d50f6203940c0406780ce00cc3918b57029e00cc39184fb138a0394643927f17ea17540c0c1d501ae031c707414f8066479439187070e0209a40e381c50f624c4441d927f17ea17541cf406780661c8c00289a900ce1b148e1823080cf27142c7806681ff4e8407f414b85ae37ca063c9c512e2031c4c9414798ee0d82056c5f90439009e0568beb004e00140a783c5036e06c405288bd1d520b2c75540a59cde0b2c7364027804e01140a391c0804f00dc2c985a70b7e175405680250e3201645f58027030212d439183e902962fd2013c02706c20d3401685f700ea02920c0c3610b26169c0e68497050e160432984f30fc102b60c08361015a0204025880a815b060401b85930b4e16fc2ea8361274231dc1c783e5015a03fc5fa898f03e6) (ReplayFast.packedGroup 6 0x1760348001014e024c0b3802306120172049c0a70142024c0a7405d938a01a40008167014e043c01380d902f60894050809b145619141dd80690002133c0538085016a0acc81780b90cce10043f78ef10fce017434c8f1d096a0c6a05ac0a1013628ac01681d30c8a01a40008167014e02d412e8263060e0f8c07387030ac607048608fe11f863f747bb8f5b1cfa0d4c47e40e7892e074c00080a70a620c6a06cc167033a029c0878027006a028406c8703028e07040b08319095a039a0a3c19d0bee14bc093c1d3057903660ce812502ce029c0878027006a026c05086f718f600b40b081d3038202ee860831a804f029c0b380b50baa03640e680cf00fa037c0a38297021e27145fa82bb024e12d4860870303821b14094802705e23c6c07281eb136e02ec4d34027804e3cf417b86991fe903662ea80a702ce02d406b818503a6125c27b830f06a20c0425a84b7087e425c143938d1b160e641c583a101b203dc298870302ea494a0c2c19d014e02d404d80a10bee00b40e884f51456039c25a84ad0756035c2ea82ed030a0c7c0d38023015e0dbc11a4167814e067415a81fd061a062c08580d7096e03ec0cb82ed01c6031a088c02d02c20a1c161410b814e0c6a07dce2705ee38b2049c0a70136067411384ed07b21c640de81b300b246240e9864103f5002e29d944d0df6159c1144001822209a40fe826104ce01a40008f051dde3b7c76484b5096e024c1a88f0d03f23892000c11104c2099c134806900020afc0498ecd01f63b8c005800681f71be43658f2a8017147c36f83530c5e08f43ca88070dd21acc0b386fd1e55000613481fd04c2099c28f800b0df61bf4003821b1d8e3b740008efc8017044413481fd04c2099c03484cf014e021419a82270432080442c875b0016008c12a8ec71dba426c77d811901f604140fa810a8017086403480a7022209a40fe864f04c2099c28f8f2f096e07740ec85330015080610c8227022209a40fe864f00d2029c12782551e5e12dc10081dc84ab008c11580e503e5093e10c8069022209a40fe84cf1de6426c25b8200843308a42b38227022209a40fe8069033a12d429a8ef31e5e1be401182191e5508060538229018a02d43fb826104ce09a428f81a5263e229c0ec86df0df214cc00580d50b461c5c34d8ec71dba3bf4746832d2139002e76d8eed1e02002c74f41d9914e089c1948007037a07644978f01045626720ecc0230e1a3bec72e84ff0455044603481110df21bf40b384b51e3a001c3868f2282233c7c04280a70c9201a4267805d0fca1db413481fd0222080419a82290e02160c78a8533038204a47918be3148e03c40ec4201833a09a4333808300d2029c04d86fb00f20eac0508719010a1924267805d0fce20cc3f287ed03fa03142ea824d080202e410084b71e29093626789c5081e0032088c6530c9e04e4130826700d2029c04d80a10a3e093c07b86fb049a3f347e18f7319be1acc08884091d61093e13481fd0ca601a438084a3050a093c963835107663e82127c4b51e29093609c819d0a3e03dc37d8079012200b40e983ab09e605cc14384b51eb63ddc0008fe080d3029c28f812b00d2093413382610df61bf404a8fed1f8a3b3c7bc80011fd509360958719033a048c053830880d3029c04a80a7033a048c030812b03aa01a4126826904ce3b3c3028f331dea0f8437e93d8849b04ac38c830884970bdc7e1424982aa1c120f5c1eb1359087e16b8fc28437032c1ab89b8843313f41154211860e2182034c069014e05ea034c0a70102069417a821104ce3b3c78b80e500d20a2c12787892162147c10f4069814e0094030808105ea084413482671e2e0394767851f034a035c034826f049d084605380810422029c1924211814e0bd479841f9820a07d61458d8481f3092412584ed033a04d45b081b300b2006c07c4143833a050a0f0c3ad296900e601c84708313100c12a82eb1b69050e0bf81f880c301840ea83cd028601040de812b0e3206bc43c8308828706bc09585d5048201842b681d50582009430386fb0ce207d48b4865f02fa06240a1805305620cf412685f6828704ac37d81f502fa01840de82c1033a06bc8b481d5079a15ac1178025028607840b086070ce2179493885d502561bf432a825729560c1c68f89c504323b3c1d794f90805050e09586fb03ea06240be8061037a0b040ce853500fe181c33885e524e21754145815303aa0f340d28323029a050c4e292370432095c10a82111d9e42ac10d87891d160aa40bdc0e5138d050e0ea83cd02561bf437d8007246e0bcc1e88f1717063b3a030c12b02f61bf40ea81c702860182154cfc51fda3de41a9837680c304ac38c81af00c20c22126c4f707c505ee0bd824d069105ee0e381d50286067409582c1004a147c0d2947507d20984303927104ce1bec33885350bca11ec12b826928d60aa40bd821d86b608744e242a987e6087c15480070ffa1acc36443f38a0213f46098e811cea000473243e983aa06bc09581c702861c6418481c7038207540a184850a661c0c00e93b2879b01548614313879a0fa434783ee829f201427681bd0625005e0a7801681ff03fc00b4027804e005a1d5c3ab002d0c261848016866f0cdc00b431d863a005a19ac335002d0ca61948016868f0d1c00b43138626005a18bc317002d)))) (q (q (ReplayFast.packedGroup 6 0x1c1a05bc0a706d60704427881b063618d413486f5232a4c9407640b18482057c05881fd04d202da058c0b7016202f418d836b049102f60c180b7048e020205bc0b106c202dc05e803302be15ac2b6817f008207dc21d81c7038a047402a86d302c2068c33a82ee817b02dc0aa82490e0e071c0e2886b1076021a05bc0b7017a0e241b140bd848211f411640b7816e11dc12040b78c6e02c4a7081c481632f2c0588389019a055412081fd01b2039c13481c5016e02f425b85330e0249fc0c59475002201cc0718404817b02c40fe82690712033406c8362816f05549ca8393145608a42b38241026a02f41c781fd016203340e38491029a03e437c80b7096a4a3207cc15503bd02de37c928d096e18dc05b8d410221039e0aa819d01f103360ce8246816303340aa8bcb0482039c38380b102cd039e034842f033a05fc2768227245620140de840c819b07140e380e70712092440c80cc81cf07140c380e7033a05fc2768127054d039e2b58037035d025e0858da105b23c9a016c34305c6069401680fb005500b61a181a50102025c01680750226476c17b80e71cf1025e171802b0686069411889c70306025c09285670e9a476c8af4097834a193c3298183044205cc134823102aa000c37d82850a7608ac03a91db012d044e1a184751e0500a60148dde820b0f5c819409d813a05541ff825f020902763298155013a001408983fe813b07140e38209045a4c7c1e5836724fe0272089c30d021b035c04e8d7106ce06dc40d8d6a820b12dc186818b01ae02746b78d69059a35ea07fc15501f30a7c01840f7831a011c45e95032479031e06380f7013a02fc52940f7818e027455940f581f60202079c55712d1039e0d58eb48133104c7794067893e0ce202dc0e7010100c6033897080530e141918133071900460088da305b23ca2008c01105f2368a008c02900223524682860b01310046008802918ba03e42568f1b006203d421f823f00b60224079840901ee1bfa07acc5d006242ec25b84b517ce162c00f80f50209016e62e8031217612dc256823f25c620640448e171d0e3d9472090151d7e046c0da820500b60cc409d40f981f200441758fe681f300440148c5d01f2043411f808901fd03e6008802901f2043600f80fe820b3d9472090131f064054743810520aa15d207cc569002200a462e80f901ff0bac80540f981124c440a44011805231746e08dd516e2182c212842902fe004482e913d095a06ba014cc5d055e37045b882911b9e00a46eb8031990e060c256850c80530a446e78b7118ba00c47a384b31076363c85d8dad095a03cc2c585090056360c171802881e712b441d823f1032058a018c6b30522373c5b88c5d217636b407984fb0062360c07ac183095a1422079d0bb1b5a20646c18501006102b625680ac81db0c4c07680f30d360faa079d00505963fda076c6a307e103760ce817f09da02b2029d44d23aa4d6c090942500a608ea056c3ab0249024e62582f718b102463b190e2810709a408a407d86a20c3c180402d80fa00b2030c4b7218245e202ec07f096e0432010c5d504ce09a42f5400381f210cc04880030636002e37d800b05f5007629d86fb0635000e07c8071117a024403080f308664c94001801d015200543b19239039e12c41d584f90a321bf418d401d800603e445e806101e64c94333801d0c0e1bf413482530ce2020c32e80ed0755007607c809108660c6a001c0f90122018407b80f302aa1c6400188bd066e03d40be843300ba175401a8b97034a01c40b2808502a601640508645028e0074338841701ba0a3c10a90ab004209a41318093015900863fb83e3251a0cdc04a85d50cce15eca3a83f50e060e9c324890d150207bc3be903b0eb61cf43e1824d138e044c0608b2b0c5a1312001c0f9012210cc00182610635000e07c807125ea02a402485d50866024407f8279002a00842f586fb24e20e1c0018365262903fe134831a8123018407b80f301f210cc0a986670e32016421780c9095a017404880ff107610240e7839b072a020c98a825d06c903fe03a804da3b60132030c0f9035e10cc38c8309012a03e407f807502a6032403080a900923b3c8ed92f50baa039c21986070dfa49c413082690ce209d43218ef50cbe0e1c173821d0dde24341628abe81ff03e421980fe81f3025408a9327029e01049388115264e03e40c4822f0082060c0bb8061057200120a7c115264e054c38c805901ee0f3c1b1814f0812071400281f11815053e62582f9169d043e1ba82af05f23c62085c2af070503fe1649271070103ee0ce817f0a3903e60c083b881cf05fc0d740d9a98209c402a81c6816b060c10b40ad84d201f204dca1514ee29fc1d68305032101f603e82cb1f8d024e1ac82d7059610bc1888e7f1ef60cac5cc407d885e0b3c10f406980ba029c0508193084e21ac0de82270e3203e202ec0c5000100b61258fd0804f037c03e8035130e03fc4d1400180d2024c00080a7013602840ce81a5004e0a2c01a805d052e016405a84ad012200b40e990c10a62070418c8323044a02b400382f71d2e3b4411187891d163c241aa8376815b3c0c78c8e91000e0d5405640b58002042a02ec05d00d20004013809302ce029c07b831b096a12dc05a831f01f603540f986a701c603941838ae2816b0c7c78c86951e39) (ReplayFast.packedGroup 6 0x18c06593f480d301a44b84047808e00aa034c0cf006608c2033c033000603dc0084039a06e40ec1058038801300244c14039a72200e200fc4fb003d018625b8060807700ec9fc405f82fe0de2029c0ad240d013e06e81d4808305fc02f4013802601fa01bc0b1165500c60588b26805f1ae414c4027806e023a012c0b101bd003e0588103066a037c06780330192010c0f3802517ea00dc0e6803506c243042ea800f0606083c017837d004e020c022835104fd00a603a92f4803f023407282f5027a3c5a00bc0af01e62712005c18302aa085c1c4818300d2055414f80b1005200c4040815d284a0ed40f28155270a0b440c18155002e02c4854800b0ca60a7c020809500de007c101808d096a0272020c18302aa005c05890a900160a7c029830d0306055414f806f0082007a018c155005201a401e826907fd00a60aa80890636060c1248155053e02c401480811076457c034402982aa02240874017816200140c18155002e1bcc380926f28de00a40bf837f054613b41398079096a175441640298052055400b86f3049209a413081048053060c0588155053e005c0368140802f005c0c18155053e49bc06b401782aa49bc00b401f830603fa00bc1830052005c0348155053e013c094802b0baa031c1528031073a01cc5b9816d0ef2007c3b6936900dd013e0c18029002e01a40aa829f00561754063818f00e605b46ee81b71bc900a60c1806907ae055414f80b124ce0db40f283fb02b605641db86d9018e00a200bc017010d0106046810c802f05540af828d009e019c1d882590ad601dc02091eb002d01de058880307ae0554920926f01b6470c9198663229a2e92033c155016201dc0cd946907fa021c18588630caa091492991c2802f060c0aa829f0162105400b876300d2010404f90c700de05c40dc8066810f02c4048808681b70c2c12283c0810f01a400b803c80830f5c0aa86530e0e092430a835f010e01040af9392802f060c058876302aa0a7c135801701b503b652083c9285a2842074c1290229039e0af92f081c30c1408440898112321c3834067a2a2019c6bc833b1b81036638e8a4681a7085c36e40cd8e32085a064c00317ea0042030c1cf00c248f205ec20d015102de11880aa80a3014441740ad82fe430413940ab8e3a2caa023c3d5026d002e00f80ad0156011c0058004815b011c0218005003e06c478940ab9e2606a4731408b809602d4213406981620012023c08b038a001200fc0ab1d7a057c00f8ec101563af461b8c3905ee0b5c1578eb91d760d1c6c8401f81563af400f848317d63ae41658ebb008e01a4920401f81563af40af8d91186e30e417c82d91d723aec044801f02fe1d82055c4cf0255011e05585f5008e39241a58eb68157364417c82af1d723b0498880ab000901fe00a804504f5018603f8060814b18dc2044081a84a476a037c05b03e6057c03780b1000a29fc1b683a480df02c4002806b138a133c38c8a530b46057c046828315c202c400288630d222bec58a812f06e206ea036ccd507ae4f9c12f82d480d71c64032c183053d016e38c812a80b3029c02c84cf00d6016c267816880b3029c035804300de01947d7805905ae012c2148fa30ba60322032c08100ca010c0258317084e13bc85d806f00d6002c136915700d90206032804300960c5c213850700d61c0a032c06b060212d425b806f00d60c04064861d17ce0dac015815300ca0bdc04040659f2e3ee471d8fbb1eda3e2c7db8353040e019416682430f2217f432b86e10f3102067cb8f9b1f3e1c347d0868d00063e62037c06b008601a418e842f060101ae035802b00d210bc0378ef509060262037c4cf012a04ac160829a80d72fac053851f2482010c05882e100d63e4c2908f9f0df61be41f7826517c62caa035c0a70596147c9208043014a0f140d2826105fe099c763832b12ae1e24745837706f60d4c1f386fb1f5501667ca8faf1f1208dc7384043837a002a01dc07f034606b408381cb229a084c9124035838a002e053800a8037136c06093d126d1002e01a80430e320164005842f00ea01a41b08be7019241741b585df0ba6060c1b487030382011c394829900361b740bf80ad033d006e08f80b1027e0d0419f849104da084418783e30c8a0a840e1400b8086002c00d853b05f5006e02181830e3201640d2831b00d6109c85d8429100a18540158361032a0384744884f038204b41a7801b2632034c01d814a806b48f40bc81ff070e01bc06780351a6101f6058807c80df48f4a3580a7008602c40bc8b9103fe000c062802b00de01f61878263055901be0218003038248f40378179172207fc41280b101fa0d4403e9097115606fa03ec0b106a2147c03e86fb248206fa03ec0b104da42ec5b1807d06d61c0a021c12b02be02dc0218183042e020418d836b0e09010e0958183024a2fac05b92410056010c48a86f90ca6099c1be8195025a3a2419680cd263e0a248f586bf27b60d1405e40cd816e490401582671d1204b40ca832d17d60cd4021946b03c6174401080bd8afe1042021c043016f01a4114842f0cb5010e0e0802b014e03341b580bd005602dc05380cd06d604b40e0834f01420cd40d286530df2099c13081951d1203a40c1881b2632085c021803b02c249f46f840b7805602dc066c7052482245205ec31b20ae)) (q (ReplayFast.packedGroup 6 0x4421780012481004e38c80270e021c143298153264a19c48f5805705020b9c00983bb0039004e13082690ca619c414091eb0016008430b80350026003c14785f5002100a638c87010e0a002c1c38395072e00b40198153264a015c01080450556098401a80cf001e003401495030add00d6325946b00b20ba410d40338e321c14133826907d900b61338387072649c4671402780d6009c38c808b006600d437c831b005a10bc03a8001009900d6005871900be02ac01a8081121900d6021890c8067002c38c808b06d60d3418d80430df2146448680aa805b20ec18d40278e32009c05a8088804f0d8c38c8209001620ec0bf80b7006a1e6a012c71d0005008e0af805a803f0b84055401d8306034a004c08d0011006e13b8008802b4da40044013830623aa008c183099900360c18580800f19bc55440038016000c0bf8007002600140068037018a209401582e102be406c32a80a7006a0474246848b00aa00ea006c003002600140088007019e00d4523800902ca136c0bf80cf018229dc0068b2b130a46146fa8bfd0ef219f493e876d03d24da402884ff1e2d004e0048011000e000c0bf8013213200540608a77001a2cac2a28047003d0056001817f019e290c50782310a8a011a009c0070006033c52380090022001c001817f15b22cac17e8131003608c42a280850caa039c0154011964e001e0048003060a0f240089099000e0eb434b93f50f861f1481b8013000a0314412802b17364ac456440138eda05fc2e6400780120044182800302fe159c0678a550026001c00240138836002484c83c914621a1418293c7147e40643e190370e221b7c8b782308023000c0bf856d0ad6033c0098005002a00740088165142a05ac0b68a3f064200aa00ec009000a00541e4830502fe160c2b6856b019e0eb434b8b6f27ea1f143b681db276215740ab832701c21ef4589401580120f24182817f019e00541d6869727ea1f143b693b115ba4b741934015819e0052009c00302fe15b42b580cf006a05940098011002b00e450a4013801200d40b283c9060a0eb434b93f50f8640ec011401180120c1400880ed0b2e40f49fa401180120c1450a8a55002a26148c283a70752526c3bf867d147209f442d87bd077a0cbc07282c7060e3bc2003c0c50056167c41280c5000605fc06783bd147e295442b86e7034213ac39d8a39006a059429482e1085e057c05180ef242d000e00481830022000c0058033003a009c0128039142a048c51880cb0d0a001c0028013011a00b41b98a3f0c4a0f7c45e904509763692016c009011a366445e802c800f00440058033000600740138025019628c401c8a15012a00d40628825005628fc14a86e705be06841ce80070c9228e441d82db063500e600492dd1461009e0c18123148e009c0f6800c804f060c0048095004e048c53b8ad9039e0bf434283d3007240dc958871100561b7c062894700a6004c030942523b620641b14039801203043ab876b02324da404280e8803b060c091800b2132003400e80258e6e002200ed099142a00740028009060a042451f83dd004a5114a4d4025802a52d40b2816d0f86457c015917f05a60c540ae401d83060024019803502ca02540138123130a1de43be903b0efe1db43ad87c310b6233c512801507520d740a880b305b60c1452a83bd0526039405c8c4b023243041ed40158012261481d87c3060a52d2001c01114a6002c59381830012004401981250006165c182801521324fd43e1903b003a00d40b28023930a29fa00ec009060a165c9fa87c70eb6001401f80bf01720234559830704fa365c07e9383017900560088ae10306002417e82bf006602540928003001600540948115003a021402c8b270b2e028431687c70eb6046408b80b901c601f411c809a803b060c0048033002a04a408a82fd004e048c092800522be004c038809101520cdc07a80490aba1bc404980ba802b294c0058b2700120eb406181988027060c0028027024604548af8071015200540258061063609a404c401180660024012800500220b440048025004e073411381d5009e03ec02984ad0df6025a008c183001200940088033060604940918023002617d405480710039008e0c180090066048c0128005011a0c0c01381cd007a0d8c6cc805d181500460198009004a0d32004c00b1372019c4e38011000a00e406289c909d607b400483e52132032c4d0802303421a1437389a9006a018c0b287f9085e0b840af81d680cf0044002803903da00241f281511352008c06290991392032c0d04063806a03bc16e91bc80730044002800f12e2260c1f28023078e27142c781c908b2018c3e187c50eda076c01c94c880c7271407590ed03c2264c065806313620dbc4d482930172101a008c069034a271c0bf806d002226c403989710d0e26a403b898304a20e7c5fa806680ef0ea40804073802226c41e4806d00d2271c4e284f101d626a44c986db081500460368069138e27141e18373002211644b8858f113213c424c80c713521f1436d876d0952076a008c06d00d2271c008898302d601ca008c1cd034a2fec4d4816f005601ec0a1814517ea03ec008407380da0dcc03489c70b464b9c3aa802b075228144d4406d830601a406689c680d30f9401189c500d24ec43b687c5075a03ac24c89931362) (q (ReplayFast.packedGroup 3 0xc38c83a300061c6401387050ca60004a59822c8003000c000836300060024013800b01aa000c0128719001e02d400684b50255003638c870500de002c05580e50e02025400684b70665003603780ab01ca036407885a3012a006c56c8307214e0ba41c8838704b64f6c3339475080203443f981290eea0052004c719004e1c14329864f02720004380800b000a04ac0048b4f002212b405b817f00820294006802f053900461b180018e32009c3828269004e1c64005802900261c14327826704c208cc15b8045000200445f9927d0c9651ac322805905ca086a008c3bf00321d2c345400180ca192c9dd946b092e) (ReplayFast.packedGroup 2 0xc38c80b50006000438e87190746002c595800500161c641d18089001e005c06b80310baa02ac07280071c1d000600187190016009400081cf0012003406280111656001611880048023010402f400d8e3202d4005801f0055002601180028003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33727 : (runProg 6 (evenMask 217) (s33727,get4 s33727 0) p33727).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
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
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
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
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h44 h56 h62 h63 h72 h80 h84 h92 h102 h103 h108 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s33727 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,Z7782,(R u1 Z3 1)⟩,⟨(R Z774 u80 80),(R (R (R Z5027 u62 62) u102 102) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1658 u80 80) u92 92),Z6210,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u49 Z2530 49),(R Z6948 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z4043 u62 62) u72 72) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1077 93),(R (R Z5296 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1860,Z6364,Z1860,Z1860⟩,⟨(R u56 Z2791 56),Z7255,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z357,(R (R Z4462 u62 62) u126 126),Z357,Z357⟩,⟨(R u56 Z1216 56),(R (R Z5636 u62 62) u126 126),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u44 Z2152 44),Z6548,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R (R Z7433 u16 16) u80 80),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z544,(R Z4777 u72 72),Z544,Z544⟩,⟨(R u29 Z1474 29),Z6034,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2328 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3467,Z7611,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3793,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z907 u20 20),(R Z5093 u102 102),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1754,Z6256,Z1754,Z1754⟩,⟨(R u49 Z2577 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u84 Z181 84),Z4130,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1124,Z5454,Z1124,Z1124⟩,⟨Z1943,(R Z6408 u92 92),Z1943,Z1943⟩,⟨(R u56 Z2853 56),Z7319,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4547 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1304,Z5710,Z1304,Z1304⟩,⟨(R u44 Z2197 44),Z6584,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u56 Z3284 56),(R (R Z7451 u16 16) u80 80),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨Z563,(R (R (R Z4824 u62 62) u72 72) u126 126),Z563,Z563⟩,⟨(R u93 Z1497 93),Z6080,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2395 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3534,Z7651,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3852,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z960 u20 20),(R Z5139 u102 102),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u103 Z1809 103),(R (R Z6300 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2615 113),Z7158,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z262,(R (R Z4246 u62 62) u126 126),Z262,Z262⟩,⟨Z1152,Z5516,Z1152,Z1152⟩,⟨(R u103 Z2022 103),(R Z6452 u92 92),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2939 113),Z7387,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z489,(R (R Z4668 u62 62) u126 126),Z489,Z489⟩,⟨Z1353,(R (R Z5845 u62 62) u126 126),Z1353,Z1353⟩,⟨(R u44 Z2243 44),Z6618,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3339,(R (R Z7477 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R (R Z4869 u72 72) u102 102),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨Z1553,Z6118,Z1553,Z1553⟩,⟨(R Z2485 u80 80),Z6843,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3613,Z7687,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3976 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1025 84),(R (R Z5220 u62 62) u126 126),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u44 Z1832 44),(R (R Z6334 u16 16) u80 80),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2719 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z305,Z4378,Z305,Z305⟩,⟨Z1184,(R (R (R Z5557 u62 62) u102 102) u126 126),Z1184,Z1184⟩,⟨(R u56 Z2049 56),(R Z6496 u92 92),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u63 Z3011 63),(R (R Z7413 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z510,(R Z4753 u72 72),Z510,Z510⟩,⟨Z1406,Z5992,Z1406,Z1406⟩,⟨(R u45 Z2305 45),Z6694,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3417,Z7533,Z3417,Z3417⟩⟩,⟨⟨Z715,(R (R Z4964 u62 62) u126 126),Z715,Z715⟩,⟨(R u93 Z1593 93),Z6158,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2513 113),Z6912,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3649,Z7739,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3741,Z7795,(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5049 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6224,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),(R Z6984 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z148,Z4062,Z148,Z148⟩,⟨Z1091,Z5420,Z1091,Z1091⟩,⟨(R Z1868 u108 108),Z6382,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u103 Z2832 103),(R (R Z7293 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z365,Z4474,Z365,Z365⟩,⟨Z1229,(R Z5654 u102 102),Z1229,Z1229⟩,⟨Z2171,Z6556,Z2171,Z2171⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7438 u16 16) u80 80) u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z548,(R Z4801 u72 72),Z548,Z548⟩,⟨(R u93 Z1485 93),(R (R Z6044 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),Z6766,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3493,(R Z7635 u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3800,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z922 84),Z5103,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1761 u102 102),Z6270,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2587 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z189 u72 72),Z4151,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1136,(R (R Z5462 u62 62) u126 126),Z1136,Z1136⟩,⟨Z1948,Z6416,Z1948,Z1948⟩,⟨(R u56 Z2859 56),Z7333,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z459,(R (R Z4581 u62 62) u126 126),Z459,Z459⟩,⟨Z1318,Z5733,Z1318,Z1318⟩,⟨Z2215,Z6592,Z2215,Z2215⟩,⟨Z3318,(R (R Z7456 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z568,(R (R (R Z4836 u62 62) u72 72) u126 126),Z568,Z568⟩,⟨(R u29 Z1501 29),Z6090,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2412 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3564,Z7656,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z969 84),(R Z5148 u102 102),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u44 Z1820 44),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2628,Z7187,Z2628,Z2628⟩⟩,⟨⟨Z268,Z4316,Z268,Z268⟩,⟨Z1161,(R Z5523 u102 102),Z1161,Z1161⟩,⟨(R u103 Z2027 103),Z6460,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R (R Z7400 u16 16) u80 80) u92 92),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z497,(R (R Z4702 u62 62) u126 126),Z497,Z497⟩,⟨(R Z1357 u92 92),Z5960,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u44 Z2249 44),Z6656,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3357,(R (R Z7482 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4892 u62 62) u72 72) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z6128 u92 92),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2492 49),Z6851,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3618,(R Z7692 u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3990 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1034 84),(R (R Z5233 u62 62) u126 126),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u44 Z1836 44),(R (R Z6341 u16 16) u80 80),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u56 Z2737 56),Z7224,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R Z323 u39 39),Z4384,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1197,Z5588,Z1197,Z1197⟩,⟨Z2083,(R Z6504 u92 92),Z2083,Z2083⟩,⟨(R Z3023 u60 60),(R (R Z7420 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z517,(R Z4757 u72 72),Z517,Z517⟩,⟨(R Z1410 u92 92),Z6000,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2315 109),Z6713,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3434,Z7568,Z3434,Z3434⟩⟩,⟨⟨(R Z721 u80 80),Z4980,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1627 u16 16),(R (R Z6176 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2517 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3656,Z7744,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3761,Z7816,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5064 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6238,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2554 113),Z7010,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z163,(R Z4086 u102 102),Z163,Z163⟩,⟨Z1108,Z5436,Z1108,Z1108⟩,⟨(R u45 Z1879 45),Z6390,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u56 Z2843 56),(R (R Z7297 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4506 u62 62) u126 126),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1254,(R (R Z5670 u62 62) u126 126),Z1254,Z1254⟩,⟨Z2182,Z6564,Z2182,Z2182⟩,⟨(R u63 (R Z3233 u61 61) 63),(R (R (R Z7442 u16 16) u80 80) u92 92),(R u63 (R Z3233 u61 61) 63),(R u63 (R Z3233 u61 61) 63)⟩⟩,⟨⟨Z555,(R Z4806 u72 72),Z555,Z555⟩,⟨(R u93 Z1489 93),Z6054,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2356 109),Z6778,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3500,(R Z7642 u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3827,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,(R (R Z5113 u62 62) u126 126),Z926,Z926⟩,⟨(R Z1786 u39 39),Z6280,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2591 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4183 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1140,(R Z5476 u102 102),Z1140,Z1140⟩,⟨(R u103 Z2007 103),Z6428,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u56 Z2866 56),(R Z7343 u92 92),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z472,(R Z4596 u102 102),Z472,Z472⟩,⟨Z1327,(R (R (R Z5759 u62 62) u102 102) u126 126),Z1327,Z1327⟩,⟨Z2232,Z6598,Z2232,Z2232⟩,⟨Z3323,(R (R Z7462 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u44 Z575 44),(R (R (R Z4847 u62 62) u72 72) u126 126),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1506 29),Z6098,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2435,Z6809,Z2435,Z2435⟩,⟨Z3581,Z7662,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z979,(R Z5160 u102 102),Z979,Z979⟩,⟨Z1824,(R (R Z6314 u16 16) u80 80),Z1824,Z1824⟩,⟨(R u124 Z2668 124),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4334 u102 102),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1170,Z5532,Z1170,Z1170⟩,⟨Z2041,Z6472,Z2041,Z2041⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7405 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z501,(R Z4734 u72 72),Z501,Z501⟩,⟨Z1368,(R (R Z5972 u16 16) u80 80),Z1368,Z1368⟩,⟨(R u44 Z2257 44),Z6664,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3382,(R (R Z7487 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4911,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1567 29),Z6138,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2505 49),Z6860,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3633,(R Z7699 u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4002 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u84 Z1039 84) u92 92),(R Z5259 u102 102),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1845,(R (R Z6348 u16 16) u80 80),Z1845,Z1845⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),Z7230,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4416 u62 62) u126 126),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1201,(R (R Z5606 u62 62) u126 126),Z1201,Z1201⟩,⟨(R u109 Z2116 109),(R Z6524 u92 92),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3034 124),(R (R Z7424 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z524,(R (R (R Z4766 u62 62) u72 72) u126 126),Z524,Z524⟩,⟨Z1416,Z6012,Z1416,Z1416⟩,⟨(R u109 Z2319 109),(R Z6720 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3455,Z7577,Z3455,Z3455⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4989 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1631 u16 16),Z6186,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2522,(R (R Z6936 u16 16) u80 80),Z2522,Z2522⟩,⟨Z3675,Z7754,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3765,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z901,Z5089,Z901,Z901⟩,⟨Z1735,Z6246,Z1735,Z1735⟩,⟨(R u113 Z2558 113),Z7030,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z167 u20 20),(R (R Z4114 u62 62) u126 126),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1117,(R Z5445 u102 102),Z1117,Z1117⟩,⟨(R u109 Z1917 109),Z6398,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2847 56),(R (R Z7303 u16 16) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4518 u102 102),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1287 93),Z5693,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2186 u108 108),Z6572,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3264,(R (R Z7447 u16 16) u80 80),Z3264,Z3264⟩⟩,⟨⟨Z559,(R Z4816 u72 72),Z559,Z559⟩,⟨(R u93 Z1493 93),Z6064,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3506,Z7647,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3841,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z936,(R (R Z5125 u62 62) u126 126),Z936,Z936⟩,⟨(R u103 Z1796 103),Z6292,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2605 113),Z7094,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z247,Z4206,Z247,Z247⟩,⟨Z1145,Z5494,Z1145,Z1145⟩,⟨(R u103 Z2012 103),Z6436,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u113 Z2927 113),Z7361,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z479,(R (R (R Z4616 u62 62) u102 102) u126 126),Z479,Z479⟩,⟨Z1341,(R (R (R Z5800 u62 62) u102 102) u126 126),Z1341,Z1341⟩,⟨(R Z2238 u108 108),Z6610,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3328,(R (R Z7466 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u44 Z585 44),(R (R (R Z4857 u62 62) u72 72) u126 126),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1529 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2475,(R Z6838 u92 92),Z2475,Z2475⟩,⟨Z3591,Z7674,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z88,Z3884,Z88,Z88⟩,⟨(R u84 Z1018 84),(R (R Z5185 u62 62) u126 126),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1828,(R (R Z6326 u16 16) u80 80),Z1828,Z1828⟩,⟨(R Z2705 u61 61),(R (R Z7196 u16 16) u80 80),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4363 u62 62) u126 126),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1175,(R (R Z5540 u62 62) u126 126),Z1175,Z1175⟩,⟨Z2045,Z6480,Z2045,Z2045⟩,⟨(R u124 Z2987 124),(R (R Z7409 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z506,(R Z4741 u72 72),Z506,Z506⟩,⟨Z1380,Z5982,Z1380,Z1380⟩,⟨(R (R u44 Z2268 44) u60 60),Z6676,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3393,(R Z7521 u92 92),Z3393,Z3393⟩⟩,⟨⟨(R Z693 u16 16),Z4932,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1581 93),Z6150,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2509 113),Z6882,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3642,(R Z7722 u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4013 u72 72) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1044 29),(R (R Z5275 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1851,Z6356,Z1851,Z1851⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7242 u92 92),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u103 Z346 103),Z4431,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1209,(R Z5618 u102 102),Z1209,Z1209⟩,⟨Z2133,Z6536,Z2133,Z2133⟩,⟨(R u124 Z3080 124),(R (R Z7429 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z539,(R Z4772 u72 72),Z539,Z539⟩,⟨(R (R Z1438 u20 20) u60 60),Z6020,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2323 109),Z6726,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3462,Z7589,Z3462,Z3462⟩⟩,⟨⟨Z768,Z5005,Z768,Z768⟩,⟨(R Z1654 u92 92),Z6196,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 Z2526 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3719,Z7765,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,Z7787,(R u1 Z5 1)⟩,⟨Z776,(R (R Z5040 u62 62) u126 126),Z776,Z776⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6216,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2531 49),Z6974,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z139,(R (R (R Z4044 u62 62) u72 72) u126 126),Z139,Z139⟩,⟨(R u93 Z1082 93),Z5298,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1863,Z6366,Z1863,Z1863⟩,⟨(R u63 (R u56 Z2792 56) 63),Z7259,(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨Z359,(R (R Z4463 u62 62) u126 126),Z359,Z359⟩,⟨(R u56 Z1217 56),(R (R Z5641 u62 62) u126 126),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2156,Z6550,Z2156,Z2156⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R (R Z7434 u16 16) u80 80) u92 92),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z545,(R (R (R Z4782 u62 62) u72 72) u126 126),Z545,Z545⟩,⟨(R u29 Z1477 29),Z6036,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,Z6759,Z2329,Z2329⟩,⟨Z3488,Z7618,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3794,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z908,Z5095,Z908,Z908⟩,⟨Z1758,Z6260,Z1758,Z1758⟩,⟨(R u49 Z2578 49),(R (R Z7070 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z182,Z4132,Z182,Z182⟩,⟨Z1133,(R Z5455 u102 102),Z1133,Z1133⟩,⟨Z1945,Z6410,Z1945,Z1945⟩,⟨(R u56 Z2855 56),Z7320,(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4548 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1307,(R (R Z5715 u62 62) u126 126),Z1307,Z1307⟩,⟨(R u44 Z2198 44),Z6586,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z3309 124),(R (R Z7452 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z564,(R Z4827 u72 72),Z564,Z564⟩,⟨(R u93 Z1498 93),Z6082,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6788 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3536,Z7652,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z962,Z5141,Z962,Z962⟩,⟨Z1815,(R (R Z6302 u16 16) u80 80),Z1815,Z1815⟩,⟨(R u113 Z2616 113),Z7171,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z263,(R (R Z4247 u62 62) u126 126),Z263,Z263⟩,⟨Z1154,(R (R Z5519 u62 62) u126 126),Z1154,Z1154⟩,⟨(R u103 Z2024 103),Z6454,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2942,Z7396,Z2942,Z2942⟩⟩,⟨⟨Z491,(R (R Z4686 u62 62) u126 126),Z491,Z491⟩,⟨(R Z1354 u92 92),(R (R Z5855 u62 62) u126 126),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u44 Z2244 44),Z6620,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3351,(R (R Z7478 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R (R Z4871 u72 72) u102 102),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u29 Z1554 29),Z6120,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6847,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3614,(R Z7688 u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3979 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1027 84),Z5224,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u44 Z1833 44),(R (R Z6336 u16 16) u80 80),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2720 113),(R (R Z7201 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z308,Z4381,Z308,Z308⟩,⟨Z1193,(R (R Z5570 u62 62) u126 126),Z1193,Z1193⟩,⟨(R u56 Z2050 56),(R Z6498 u92 92),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u63 Z3012 63),(R (R Z7414 u16 16) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z511,(R Z4754 u72 72),Z511,Z511⟩,⟨(R Z1407 u92 92),Z5994,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6696,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3422,Z7538,Z3422,Z3422⟩⟩,⟨⟨(R Z718 u80 80),Z4968,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1604 u127 127),Z6160,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2514 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3651,Z7740,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,Z7803,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5058,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6228,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2551 113),(R Z6987 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z154,Z4070,Z154,Z154⟩,⟨Z1095,(R (R Z5429 u62 62) u126 126),Z1095,Z1095⟩,⟨(R Z1869 u108 108),Z6384,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7294 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z366,Z4475,Z366,Z366⟩,⟨(R u84 Z1232 84),Z5656,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2172,Z6558,Z2172,Z2172⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7439 u16 16) u80 80) u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z550,(R Z4802 u72 72),Z550,Z550⟩,⟨(R u93 Z1486 93),Z6046,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2334 45),Z6770,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3495,(R Z7637 u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z923 84),Z5104,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1762,Z6272,Z1762,Z1762⟩,⟨(R u49 Z2588 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z194,(R Z4156 u102 102),Z194,Z194⟩,⟨Z1137,(R Z5464 u102 102),Z1137,Z1137⟩,⟨Z1950,Z6418,Z1950,Z1950⟩,⟨(R u56 Z2860 56),Z7334,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z460,(R (R Z4582 u62 62) u126 126),Z460,Z460⟩,⟨Z1321,(R (R Z5736 u62 62) u126 126),Z1321,Z1321⟩,⟨Z2229,Z6594,Z2229,Z2229⟩,⟨Z3319,(R (R Z7458 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4840 u72 72) u102 102),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1502 29),Z6092,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6792 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3566,Z7658,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z970 84),Z5150,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1821,(R (R Z6310 u16 16) u80 80),Z1821,Z1821⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7188 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z270,Z4318,Z270,Z270⟩,⟨Z1165,Z5525,Z1165,Z1165⟩,⟨(R u103 Z2028 103),Z6462,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z7401 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z498,(R (R Z4703 u62 62) u126 126),Z498,Z498⟩,⟨Z1358,Z5962,Z1358,Z1358⟩,⟨(R u44 Z2251 44),Z6658,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3359,(R (R Z7484 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4896 u62 62) u72 72) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1564 29),Z6130,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2494 49),Z6855,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3619,(R Z7693 u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3991 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R u84 Z1036 84) u92 92),(R (R Z5245 u62 62) u126 126),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1837,(R (R Z6342 u16 16) u80 80),Z1837,Z1837⟩,⟨Z2744,(R Z7227 u92 92),Z2744,Z2744⟩⟩,⟨⟨(R Z326 u39 39),(R Z4388 u102 102),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1198,(R (R Z5596 u62 62) u126 126),Z1198,Z1198⟩,⟨(R u45 Z2084 45),(R Z6512 u92 92),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3028 124),(R (R Z7421 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z518,(R Z4758 u72 72),Z518,Z518⟩,⟨(R Z1411 u92 92),Z6006,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2316 109),Z6714,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3451,Z7569,Z3451,Z3451⟩⟩,⟨⟨Z722,Z4981,Z722,Z722⟩,⟨Z1628,Z6178,Z1628,Z1628⟩,⟨(R u113 Z2518 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3671,Z7745,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,Z7833,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5066,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1712,Z6240,Z1712,Z1712⟩,⟨(R u113 Z2555 113),Z7011,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z164 u20 20),(R Z4088 u102 102),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1111,Z5438,Z1111,Z1111⟩,⟨(R u45 Z1880 45),Z6392,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u56 Z2844 56),(R (R Z7298 u16 16) u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4507 u62 62) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1255 29),(R Z5673 u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2183 u108 108),Z6566,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 (R Z3234 u61 61) 63),(R (R (R Z7443 u16 16) u80 80) u92 92),(R u63 (R Z3234 u61 61) 63),(R u63 (R Z3234 u61 61) 63)⟩⟩,⟨⟨Z556,(R (R (R Z4811 u62 62) u72 72) u126 126),Z556,Z556⟩,⟨(R u93 Z1490 93),(R Z6058 u92 92),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2359 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3501,Z7643,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3828,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z927,Z5117,Z927,Z927⟩,⟨(R Z1787 u39 39),Z6284,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2602 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4184 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1142,(R (R (R Z5479 u62 62) u102 102) u126 126),Z1142,Z1142⟩,⟨(R u103 Z2008 103),Z6430,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u49 Z2895 49),(R Z7345 u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z475,(R Z4600 u102 102),Z475,Z475⟩,⟨Z1328,(R (R Z5772 u62 62) u126 126),Z1328,Z1328⟩,⟨Z2235,Z6600,Z2235,Z2235⟩,⟨Z3324,(R (R Z7463 u16 16) u80 80),Z3324,Z3324⟩⟩,⟨⟨Z579,(R Z4849 u72 72),Z579,Z579⟩,⟨(R u29 Z1508 29),Z6104,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u44 Z2452 44),Z6817,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3582,Z7664,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z980,(R (R (R Z5163 u62 62) u102 102) u126 126),Z980,Z980⟩,⟨Z1825,(R (R Z6316 u16 16) u80 80),Z1825,Z1825⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z7192 u16 16) u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4336 u102 102),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1171,(R Z5533 u102 102),Z1171,Z1171⟩,⟨(R u56 Z2042 56),Z6474,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z2975 124),(R (R Z7406 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z502,(R Z4736 u72 72),Z502,Z502⟩,⟨Z1369,Z5974,Z1369,Z1369⟩,⟨(R u44 Z2260 44),Z6666,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3385,(R (R Z7488 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4919 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6140,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2506 113),Z6862,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3635,(R Z7704 u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4006 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u84 Z1040 84) u92 92),Z5261,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1847,Z6350,Z1847,Z1847⟩,⟨(R (R Z2782 u120 120) u126 126),Z7233,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z343,Z4422,Z343,Z343⟩,⟨Z1203,Z5610,Z1203,Z1203⟩,⟨(R u109 Z2121 109),(R Z6528 u92 92),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3035 124),(R (R Z7425 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z531,(R Z4769 u72 72),Z531,Z531⟩,⟨Z1419,Z6014,Z1419,Z1419⟩,⟨(R u109 Z2320 109),Z6721,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3456,(R Z7578 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R Z748 u16 16),Z4997,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1632 u16 16),Z6188,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2523 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3679,Z7757,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3767,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z904 u20 20),Z5090,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1736,Z6248,Z1736,Z1736⟩,⟨Z2574,(R (R Z7053 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z4115 u62 62) u126 126),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1118,Z5447,Z1118,Z1118⟩,⟨Z1936,Z6400,Z1936,Z1936⟩,⟨(R u56 Z2849 56),(R (R Z7304 u16 16) u80 80),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4519 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1292 93),(R (R Z5696 u62 62) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2187,Z6578,Z2187,Z2187⟩,⟨(R u63 (R u56 Z3272 56) 63),(R (R Z7448 u16 16) u80 80),(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩,⟨⟨Z560,(R (R Z4817 u72 72) u102 102),Z560,Z560⟩,⟨(R u93 Z1494 93),Z6066,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6783 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3527,Z7648,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3843,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z957 u20 20),(R Z5129 u102 102),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u103 Z1798 103),(R (R Z6294 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2612 113),Z7112,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z255,Z4215,Z255,Z255⟩,⟨Z1146,(R (R Z5497 u62 62) u126 126),Z1146,Z1146⟩,⟨(R u103 Z2013 103),Z6440,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2928 113),Z7369,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z483,Z4651,Z483,Z483⟩,⟨Z1343,(R (R (R Z5805 u62 62) u102 102) u126 126),Z1343,Z1343⟩,⟨(R Z2239 u108 108),Z6612,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3333,(R (R Z7467 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4859 u72 72) u102 102),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z6112 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2482 u108 108),Z6839,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3594,Z7676,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3885,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1019 84),Z5209,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u44 Z1829 44),(R (R Z6328 u16 16) u80 80),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2708 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R (R Z4364 u62 62) u126 126),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1180,(R (R Z5549 u62 62) u126 126),Z1180,Z1180⟩,⟨(R u56 Z2046 56),Z6484,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 Z2988 124),(R (R Z7410 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z507,(R (R Z4742 u72 72) u102 102),Z507,Z507⟩,⟨Z1382,Z5984,Z1382,Z1382⟩,⟨(R u45 Z2297 45),Z6680,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3395,Z7522,Z3395,Z3395⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4935 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1582 93),Z6152,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2510 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3644,Z7733,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4016 u72 72) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1057 29),(R Z5278 u102 102),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1854,(R Z6358 u92 92),Z1854,Z1854⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R Z7247 u92 92),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4434 u102 102),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u56 Z1210 56),(R (R (R Z5623 u62 62) u102 102) u126 126),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2136,Z6538,Z2136,Z2136⟩,⟨(R u124 Z3083 124),(R (R Z7430 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z541,(R Z4773 u72 72),Z541,Z541⟩,⟨(R (R Z1439 u20 20) u60 60),Z6024,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2324 109),Z6727,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3463,Z7591,Z3463,Z3463⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z5010 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1655 u80 80) u92 92),Z6198,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u49 Z2527 49),(R (R Z6943 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3722,Z7767,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3738,Z7790,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5042,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6218,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2532 49),Z6977,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z141,Z4050,Z141,Z141⟩,⟨(R u93 Z1083 93),(R (R Z5301 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1865 u108 108),Z6368,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u63 (R u56 Z2796 56) 63),Z7271,(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨Z360,(R (R Z4464 u62 62) u126 126),Z360,Z360⟩,⟨(R u56 Z1221 56),(R (R Z5645 u62 62) u126 126),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2161,Z6552,Z2161,Z2161⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R (R (R Z7435 u16 16) u80 80) u92 92),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z546,(R Z4799 u72 72),Z546,Z546⟩,⟨(R (R u29 Z1483 29) u61 61),Z6038,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2330 45),Z6763,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3489,(R Z7633 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3797,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z920 84),(R (R Z5100 u62 62) u126 126),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1759 u102 102),Z6262,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2579 49),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u84 Z183 84),Z4136,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1134,Z5457,Z1134,Z1134⟩,⟨Z1946,Z6412,Z1946,Z1946⟩,⟨(R u56 Z2856 56),Z7323,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4563,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1309,(R Z5718 u102 102),Z1309,Z1309⟩,⟨(R u44 Z2199 44),Z6588,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R Z7453 u16 16) u80 80),(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R (R Z3314 u120 120) u126 126) u127 127)⟩⟩,⟨⟨Z565,(R (R Z4829 u72 72) u102 102),Z565,Z565⟩,⟨(R u93 Z1499 93),Z6084,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2409 109),(R (R Z6789 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3540,Z7654,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3855,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z967 84),Z5143,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1818,(R (R (R Z6305 u16 16) u80 80) u92 92),Z1818,Z1818⟩,⟨(R u113 Z2617 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z264,(R (R Z4248 u62 62) u126 126),Z264,Z264⟩,⟨Z1155,Z5521,Z1155,Z1155⟩,⟨(R u103 Z2025 103),Z6456,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2946,(R (R Z7398 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z492,(R (R Z4687 u62 62) u126 126),Z492,Z492⟩,⟨(R Z1355 u92 92),Z5954,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u44 Z2246 44),Z6624,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3352,(R (R Z7480 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R (R Z4874 u62 62) u72 72) u102 102) u126 126),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1555 29),Z6122,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6848,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3615,(R Z7689 u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3980 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1028 84),(R Z5226 u102 102),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1834,(R (R Z6338 u16 16) u80 80),Z1834,Z1834⟩,⟨Z2731,Z7205,Z2731,Z2731⟩⟩,⟨⟨Z317,Z4382,Z317,Z317⟩,⟨Z1195,(R (R Z5575 u62 62) u126 126),Z1195,Z1195⟩,⟨(R u103 Z2061 103),(R Z6500 u92 92),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u63 Z3017 63),(R (R Z7415 u16 16) u80 80),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z512,(R Z4755 u72 72),Z512,Z512⟩,⟨(R Z1408 u92 92),Z5996,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2313 109),Z6698,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3427,Z7552,Z3427,Z3427⟩⟩,⟨⟨(R Z719 u80 80),Z4972,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1606,Z6164,Z1606,Z1606⟩,⟨(R u113 Z2515 113),(R Z6921 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3653,Z7742,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3758,Z7805,(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5059,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6230,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2552 113),Z6993,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z159,Z4074,Z159,Z159⟩,⟨Z1102,Z5432,Z1102,Z1102⟩,⟨(R Z1870 u108 108),Z6386,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2841 56),(R (R Z7295 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z369,Z4476,Z369,Z369⟩,⟨(R u84 Z1238 84),Z5657,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2179,Z6560,Z2179,Z2179⟩,⟨(R u63 Z3216 63),(R (R (R Z7440 u16 16) u80 80) u92 92),(R u63 Z3216 63),(R u63 Z3216 63)⟩⟩,⟨⟨Z551,(R Z4803 u72 72),Z551,Z551⟩,⟨(R u93 Z1487 93),Z6050,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2336 45),Z6771,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3496,(R Z7638 u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z924 84),Z5108,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1763 u102 102),Z6276,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2589 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4163,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1138,(R (R Z5471 u62 62) u126 126),Z1138,Z1138⟩,⟨(R u103 Z2004 103),Z6420,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u56 Z2864 56),Z7341,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z465,(R (R Z4583 u62 62) u126 126),Z465,Z465⟩,⟨Z1322,(R (R Z5741 u62 62) u126 126),Z1322,Z1322⟩,⟨Z2230,Z6596,Z2230,Z2230⟩,⟨Z3320,(R (R Z7459 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z573,(R Z4842 u72 72),Z573,Z573⟩,⟨(R u29 Z1503 29),Z6094,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2421 109),Z6801,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3572,Z7659,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z971 84),(R (R Z5155 u62 62) u126 126),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1822,(R (R Z6312 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u124 Z2662 124),(R (R Z7189 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z281,Z4322,Z281,Z281⟩,⟨Z1167,Z5527,Z1167,Z1167⟩,⟨(R u103 Z2029 103),Z6464,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2970 u60 60),(R (R Z7402 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z499,(R (R Z4704 u62 62) u126 126),Z499,Z499⟩,⟨(R Z1359 u92 92),Z5968,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u44 Z2253 44),Z6660,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3373,(R (R Z7485 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4907,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1565 29),Z6132,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2496 49),Z6857,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3620,(R Z7695 u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3992 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u84 Z1037 84) u92 92),Z5253,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R u44 Z1838 44),(R (R Z6344 u16 16) u80 80),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u56 Z2746 56),Z7228,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z340,(R (R Z4414 u62 62) u126 126),Z340,Z340⟩,⟨Z1199,Z5601,Z1199,Z1199⟩,⟨(R u109 Z2110 109),(R Z6516 u92 92),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3029 124),(R (R Z7422 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z519,(R Z4761 u72 72),Z519,Z519⟩,⟨Z1412,Z6008,Z1412,Z1412⟩,⟨(R u109 Z2317 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3452,Z7572,Z3452,Z3452⟩⟩,⟨⟨Z724,Z4984,Z724,Z724⟩,⟨(R Z1629 u16 16),Z6180,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2519 113),(R (R Z6934 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3672,Z7746,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,Z7834,(R u65 Z21 65)⟩,⟨Z883,(R (R Z5071 u62 62) u126 126),Z883,Z883⟩,⟨Z1723,Z6242,Z1723,Z1723⟩,⟨(R u113 Z2556 113),Z7015,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z165 u20 20),Z4095,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1114,(R (R Z5441 u62 62) u126 126),Z1114,Z1114⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6394,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u56 Z2845 56),(R (R Z7299 u16 16) u80 80),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4508 u62 62) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1281 93),(R (R (R Z5678 u62 62) u102 102) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2184 u108 108),Z6568,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 (R Z3235 u61 61) 63),(R (R Z7444 u16 16) u80 80),(R u63 (R Z3235 u61 61) 63),(R u63 (R Z3235 u61 61) 63)⟩⟩,⟨⟨Z557,(R Z4814 u72 72),Z557,Z557⟩,⟨(R u93 Z1491 93),(R Z6060 u92 92),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2362 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3503,Z7644,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3829,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z929,(R Z5118 u102 102),Z929,Z929⟩,⟨(R Z1788 u39 39),Z6288,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2603 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4198,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1143,Z5489,Z1143,Z1143⟩,⟨(R u103 Z2009 103),Z6432,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2916 u61 61),(R Z7347 u92 92),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z476,(R (R (R Z4614 u62 62) u102 102) u126 126),Z476,Z476⟩,⟨Z1329,(R (R Z5777 u62 62) u126 126),Z1329,Z1329⟩,⟨(R Z2236 u108 108),Z6606,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3325,(R (R Z7464 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4850 u72 72) u102 102),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1527 93),Z6106,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2459 u16 16),(R Z6829 u92 92),(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3585,Z7666,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z988,(R (R Z5176 u62 62) u126 126),Z988,Z988⟩,⟨(R u44 Z1826 44),(R (R Z6318 u16 16) u80 80),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z7193 u16 16) u80 80),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4341,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1172,Z5535,Z1172,Z1172⟩,⟨Z2043,Z6476,Z2043,Z2043⟩,⟨(R u124 Z2976 124),(R (R Z7407 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z503,(R Z4737 u72 72),Z503,Z503⟩,⟨Z1370,Z5976,Z1370,Z1370⟩,⟨(R (R u44 Z2265 44) u60 60),Z6668,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3390,Z7507,Z3390,Z3390⟩⟩,⟨⟨Z671,Z4923,Z671,Z671⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6146,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2507 113),Z6869,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3639,(R Z7707 u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4007 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u84 Z1041 84) u92 92),Z5263,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1848,Z6352,Z1848,Z1848⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z7238 u92 92),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u103 Z344 103),Z4426,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1204,Z5611,Z1204,Z1204⟩,⟨(R u109 Z2122 109),(R Z6530 u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3051 u127 127),(R (R Z7426 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z534,(R Z4770 u72 72),Z534,Z534⟩,⟨Z1425,Z6016,Z1425,Z1425⟩,⟨(R u109 Z2321 109),Z6722,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3458,(R Z7587 u92 92),Z3458,Z3458⟩⟩,⟨⟨Z750,(R (R Z5000 u62 62) u126 126),Z750,Z750⟩,⟨Z1641,(R Z6192 u92 92),Z1641,Z1641⟩,⟨(R u49 Z2524 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3710,Z7759,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3773,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z905 u20 20),Z5091,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1737,(R Z6252 u92 92),Z1737,Z1737⟩,⟨Z2575,Z7067,Z2575,Z2575⟩⟩,⟨⟨Z176,(R (R Z4116 u62 62) u126 126),Z176,Z176⟩,⟨Z1119,Z5449,Z1119,Z1119⟩,⟨Z1937,Z6402,Z1937,Z1937⟩,⟨(R u56 Z2850 56),(R (R Z7305 u16 16) u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4545 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1293 93),(R (R Z5700 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2188 u108 108),Z6580,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 (R u56 Z3273 56) 63),(R (R Z7449 u16 16) u80 80),(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩,⟨⟨Z561,(R Z4819 u72 72),Z561,Z561⟩,⟨(R u93 Z1495 93),Z6070,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2386 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3528,Z7649,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3847,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z958 u20 20),Z5133,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1800,(R (R Z6296 u16 16) u80 80),Z1800,Z1800⟩,⟨(R u113 Z2613 113),Z7113,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z256,(R Z4220 u102 102),Z256,Z256⟩,⟨Z1147,(R (R Z5501 u62 62) u126 126),Z1147,Z1147⟩,⟨(R u103 Z2016 103),Z6444,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2933 113),Z7376,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z486,(R (R Z4666 u62 62) u126 126),Z486,Z486⟩,⟨Z1350,(R (R (R Z5809 u62 62) u102 102) u126 126),Z1350,Z1350⟩,⟨(R Z2240 u108 108),Z6614,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3335,(R (R Z7474 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z593,(R Z4862 u72 72),Z593,Z593⟩,⟨(R u93 Z1532 93),Z6114,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6840,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3595,Z7679,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3886,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1021 84),Z5211,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1830,(R (R Z6330 u16 16) u80 80),Z1830,Z1830⟩,⟨(R u113 Z2713 113),(R (R Z7198 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z300,Z4370,Z300,Z300⟩,⟨Z1181,(R Z5552 u102 102),Z1181,Z1181⟩,⟨(R u56 Z2047 56),Z6488,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z2997 u126 126),(R (R Z7411 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z508,(R (R (R Z4749 u62 62) u72 72) u126 126),Z508,Z508⟩,⟨Z1383,(R Z5988 u92 92),Z1383,Z1383⟩,⟨(R u45 Z2299 45),Z6690,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3397,Z7525,Z3397,Z3397⟩⟩,⟨⟨(R Z695 u16 16),(R Z4957 u102 102),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1590 93),Z6154,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),Z6901,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3645,Z7735,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4023 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),(R Z5280 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1856,(R Z6360 u92 92),Z1856,Z1856⟩,⟨Z2787,Z7248,Z2787,Z2787⟩⟩,⟨⟨Z354,Z4442,Z354,Z354⟩,⟨(R u56 Z1211 56),Z5632,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u44 Z2150 44),Z6540,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z3089 124),(R (R Z7431 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z542,(R Z4774 u72 72),Z542,Z542⟩,⟨(R u29 Z1468 29),Z6028,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),Z6730,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3464,Z7596,Z3464,Z3464⟩⟩,⟨⟨(R Z772 u80 80),Z5014,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1656 u80 80),Z6200,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2528 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3726,Z7770,Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3739,Z7793,(R u1 Z10 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5045 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6220,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6982 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z146,Z4051,Z146,Z146⟩,⟨(R u93 Z1088 93),(R (R Z5305 u62 62) u126 126),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1866 u108 108),Z6378,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u103 Z2829 103),Z7278,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z363,Z4470,Z363,Z363⟩,⟨(R u84 Z1228 84),Z5653,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2170,Z6554,Z2170,Z2170⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R (R (R Z7436 u16 16) u80 80) u92 92),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨Z547,(R Z4800 u72 72),Z547,Z547⟩,⟨(R u93 Z1484 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),(R (R Z6764 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3491,(R Z7634 u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3799,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z921 84),Z5102,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1760 u102 102),Z6264,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2586 49),(R (R Z7072 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u84 Z187 84),Z4142,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1135,Z5458,Z1135,Z1135⟩,⟨Z1947,Z6414,Z1947,Z1947⟩,⟨(R u56 Z2858 56),(R Z7332 u92 92),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z455,Z4568,Z455,Z455⟩,⟨Z1310,(R (R (R Z5723 u62 62) u102 102) u126 126),Z1310,Z1310⟩,⟨Z2209,Z6590,Z2209,Z2209⟩,⟨Z3317,(R (R Z7455 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z567,(R Z4831 u72 72),Z567,Z567⟩,⟨Z1500,Z6086,Z1500,Z1500⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6790 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3542,Z7655,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3857,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z968 84),(R (R Z5146 u62 62) u126 126),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1819,(R (R (R Z6306 u16 16) u80 80) u92 92),Z1819,Z1819⟩,⟨Z2626,Z7176,Z2626,Z2626⟩⟩,⟨⟨Z267,Z4314,Z267,Z267⟩,⟨Z1158,Z5522,Z1158,Z1158⟩,⟨(R u103 Z2026 103),Z6458,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2966,(R (R Z7399 u16 16) u80 80),Z2966,Z2966⟩⟩,⟨⟨Z496,(R (R Z4688 u62 62) u126 126),Z496,Z496⟩,⟨(R Z1356 u92 92),Z5958,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u44 Z2247 44),Z6654,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3355,(R (R Z7481 u16 16) u80 80),Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z4887 u62 62) u72 72) u126 126),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1556 29),(R Z6126 u92 92),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2490 49),Z6850,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3617,(R Z7691 u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3984 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1031 84),Z5230,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u44 Z1835 44),(R (R Z6340 u16 16) u80 80),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2734,Z7217,Z2734,Z2734⟩⟩,⟨⟨Z321,Z4383,Z321,Z321⟩,⟨Z1196,(R (R Z5579 u62 62) u126 126),Z1196,Z1196⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),(R Z6502 u92 92),(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨(R u63 Z3018 63),(R (R Z7419 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z513,(R Z4756 u72 72),Z513,Z513⟩,⟨(R Z1409 u92 92),Z5998,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2314 109),Z6704,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3430,(R Z7567 u92 92),Z3430,Z3430⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4977 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1624,(R (R Z6174 u16 16) u80 80),Z1624,Z1624⟩,⟨(R u113 Z2516 113),Z6927,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3654,Z7743,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,Z7812,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5062,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6236 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2553 113),Z6996,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z162 u20 20),Z4083,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1107,(R Z5434 u102 102),Z1107,Z1107⟩,⟨Z1871,Z6388,Z1871,Z1871⟩,⟨(R u56 Z2842 56),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z372,Z4487,Z372,Z372⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z5661 u62 62) u126 126),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2180,Z6562,Z2180,Z2180⟩,⟨(R u63 (R Z3232 u61 61) 63),(R (R (R Z7441 u16 16) u80 80) u92 92),(R u63 (R Z3232 u61 61) 63),(R u63 (R Z3232 u61 61) 63)⟩⟩,⟨⟨Z554,(R (R Z4804 u72 72) u102 102),Z554,Z554⟩,⟨(R u93 Z1488 93),Z6052,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2338 45),Z6774,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3498,(R Z7641 u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3826,Z35,Z35⟩,⟨(R u84 Z925 84),Z5110,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1765,Z6278,Z1765,Z1765⟩,⟨(R u49 Z2590 49),(R (R Z7077 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4182 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1139,(R Z5474 u102 102),Z1139,Z1139⟩,⟨(R u103 Z2006 103),Z6426,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u56 Z2865 56),Z7342,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z471,(R (R Z4584 u62 62) u126 126),Z471,Z471⟩,⟨Z1323,(R (R Z5745 u62 62) u126 126),Z1323,Z1323⟩,⟨Z2231,Z6597,Z2231,Z2231⟩,⟨Z3321,(R (R Z7460 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u44 Z574 44),(R Z4843 u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1505 29),Z6096,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6805,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3575,Z7661,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z972 84),(R Z5158 u102 102),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u44 Z1823 44),(R (R Z6313 u16 16) u80 80),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z7190 u16 16) u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z290,Z4326,Z290,Z290⟩,⟨Z1169,(R (R Z5530 u62 62) u126 126),Z1169,Z1169⟩,⟨Z2030,Z6470,Z2030,Z2030⟩,⟨(R Z2971 u62 62),(R (R Z7403 u16 16) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z500,(R Z4733 u72 72),Z500,Z500⟩,⟨Z1360,(R (R Z5970 u16 16) u80 80),Z1360,Z1360⟩,⟨(R u44 Z2255 44),Z6662,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3375,(R (R Z7486 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4910,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6134,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2497 49),Z6858,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3632,(R Z7696 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3994 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1038 84),(R (R Z5256 u62 62) u126 126),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1841,(R (R Z6346 u16 16) u80 80),Z1841,Z1841⟩,⟨(R u56 Z2750 56),Z7229,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4415 u62 62) u126 126),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1200,Z5603,Z1200,Z1200⟩,⟨(R u109 Z2115 109),(R Z6520 u92 92),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3033 124),(R (R (R Z7423 u16 16) u80 80) u92 92),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z522,(R Z4763 u72 72),Z522,Z522⟩,⟨Z1414,Z6010,Z1414,Z1414⟩,⟨(R u109 Z2318 109),Z6718,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3454,Z7576,Z3454,Z3454⟩⟩,⟨⟨(R Z745 u16 16),Z4986,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1630 u16 16),Z6184,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2521 113),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3674,Z7747,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z900,Z5088,Z900,Z900⟩,⟨Z1733,Z6244,Z1733,Z1733⟩,⟨(R u113 Z2557 113),Z7022,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z166 u20 20),Z4099,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1116,Z5444,Z1116,Z1116⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6396,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u56 Z2846 56),(R (R Z7301 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z378 u16 16),Z4516,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1286 93),(R (R Z5691 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2185 u108 108),Z6570,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7445 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z558,(R Z4815 u72 72),Z558,Z558⟩,⟨(R u93 Z1492 93),Z6062,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R Z6781 u16 16) u80 80),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3505,Z7646,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z934,Z5122,Z934,Z934⟩,⟨Z1789,Z6290,Z1789,Z1789⟩,⟨(R u113 Z2604 113),(R (R Z7081 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z244,Z4202,Z244,Z244⟩,⟨Z1144,(R (R Z5492 u62 62) u126 126),Z1144,Z1144⟩,⟨(R u103 Z2010 103),Z6434,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u113 Z2921 113),(R Z7352 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z478,(R (R (R Z4615 u62 62) u102 102) u126 126),Z478,Z478⟩,⟨Z1330,(R (R Z5781 u62 62) u126 126),Z1330,Z1330⟩,⟨(R Z2237 u108 108),Z6608,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3327,(R (R Z7465 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R u44 Z581 44),(R Z4852 u72 72),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1528 93),Z6108,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2469,(R Z6831 u92 92),Z2469,Z2469⟩,⟨Z3589,Z7673,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1016 84),(R (R Z5181 u62 62) u126 126),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u44 Z1827 44),(R (R Z6320 u16 16) u80 80),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2682 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z4362 u62 62) u126 126),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1173,Z5537,Z1173,Z1173⟩,⟨(R u56 Z2044 56),Z6478,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z2986 124),(R (R Z7408 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z504,(R Z4738 u72 72),Z504,Z504⟩,⟨Z1376,Z5980,Z1376,Z1376⟩,⟨(R (R u44 Z2266 44) u60 60),Z6674,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3392,Z7511,Z3392,Z3392⟩⟩,⟨⟨(R Z692 u16 16),Z4926,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1580 93),Z6148,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2508 113),Z6875,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3641,(R Z7711 u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4008 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1042,(R (R Z5266 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1850,Z6354,Z1850,Z1850⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z7240 u92 92),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u103 Z345 103),Z4430,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u56 Z1205 56),(R (R Z5615 u62 62) u126 126),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u109 Z2128 109),Z6534,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3079 124),(R (R Z7428 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z536,(R Z4771 u72 72),Z536,Z536⟩,⟨(R (R Z1437 u20 20) u60 60),Z6018,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2322 109),Z6723,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3460,Z7588,Z3460,Z3460⟩⟩,⟨⟨Z767,(R Z5003 u102 102),Z767,Z767⟩,⟨(R (R Z1653 u80 80) u92 92),Z6194,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u49 Z2525 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3718,Z7762,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3774,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z906 u20 20),Z5092,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1753,Z6254,Z1753,Z1753⟩,⟨(R u49 Z2576 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u84 Z177 84),Z4124,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1121,(R (R Z5452 u62 62) u126 126),Z1121,Z1121⟩,⟨Z1940,Z6404,Z1940,Z1940⟩,⟨(R u56 Z2852 56),(R (R Z7306 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4546 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1299 93),(R Z5708 u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2189,Z6582,Z2189,Z2189⟩,⟨(R u63 Z3274 63),(R (R Z7450 u16 16) u80 80),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z562,(R Z4820 u72 72),Z562,Z562⟩,⟨(R u93 Z1496 93),Z6078,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6785 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3531,Z7650,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3850,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z959 u20 20),(R (R Z5136 u62 62) u126 126),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u103 Z1808 103),(R (R Z6298 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2614 113),Z7136,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z261,Z4227,Z261,Z261⟩,⟨Z1148,Z5514,Z1148,Z1148⟩,⟨(R u103 Z2021 103),Z6446,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2934 113),Z7383,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z488,(R (R Z4667 u62 62) u126 126),Z488,Z488⟩,⟨Z1352,(R (R Z5841 u62 62) u126 126),Z1352,Z1352⟩,⟨Z2241,Z6616,Z2241,Z2241⟩,⟨Z3337,(R (R Z7475 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R (R Z4866 u62 62) u72 72) u126 126),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1534 93),Z6116,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6842,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3596,Z7686,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3974 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1022 84),(R Z5213 u102 102),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1831,(R (R Z6332 u16 16) u80 80),Z1831,Z1831⟩,⟨(R u113 Z2714 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z302,Z4374,Z302,Z302⟩,⟨Z1183,(R Z5554 u102 102),Z1183,Z1183⟩,⟨Z2048,(R Z6494 u92 92),Z2048,Z2048⟩,⟨Z2999,(R (R (R Z7412 u16 16) u80 80) u92 92),Z2999,Z2999⟩⟩,⟨⟨Z509,(R Z4751 u72 72),Z509,Z509⟩,⟨Z1402,Z5990,Z1402,Z1402⟩,⟨(R u45 Z2303 45),Z6692,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3399,Z7530,Z3399,Z3399⟩⟩,⟨⟨Z714,Z4961,Z714,Z714⟩,⟨(R u93 Z1591 93),Z6156,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2512 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3647,Z7736,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4042 u62 62) u72 72) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z5283 u62 62) u102 102) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1857,Z6362,Z1857,Z1857⟩,⟨(R u63 (R u56 Z2789 56) 63),Z7251,(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨Z356,Z4443,Z356,Z356⟩,⟨Z1215,Z5633,Z1215,Z1215⟩,⟨(R u44 Z2151 44),Z6546,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7432 u16 16) u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z543,(R (R Z4775 u72 72) u102 102),Z543,Z543⟩,⟨(R u29 Z1470 29),Z6030,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2326 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3465,Z7604,Z3465,Z3465⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z5019 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1657 u80 80) u92 92),Z6202,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u49 Z2529 49),(R (R Z6945 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3729,Z7775,Z3729,Z3729⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33727 ok33727)
