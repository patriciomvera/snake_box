import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s33819 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162419) (lf 118757188632596) (lf 57349)) (node (lf 1302683) (lf 7895981166252251250712) (lf 1302683) (lf 1302683)) (node (lf 17114325151) (lf 11543248940) (lf 17114325151) (lf 17114325151)) (node (lf 7852597349) (lf 137998641790996) (lf 7852597349) (lf 7852597349))) (node (node (lf 79791760605869320014209030) (lf 3309929) (lf 130854232637496) (lf 79791760605869320014209030)) (node (lf 57728186064937) (lf 9371657643955939688476) (lf 57728186064937) (lf 57728186064937)) (node (lf 59928551710733) (lf 1008905279020384308) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722466349) (lf 1130537658029604902) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11745222795) (lf 1597512) (lf 1071984262045827120) (lf 11745222795)) (node (lf 1071961176664227982) (lf 9371954881531346681884) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9002984002601856041108) (lf 1008922871206674496) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443662547) (lf 1062977065811017832) (lf 16443662547) (lf 16443662547))) (node (node (lf 117110136283269) (lf 8855220860888101011472) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953558553) (lf 8855211866882985787432) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056395) (lf 891797947497889800) (lf 2056395) (lf 2056395)) (node (lf 17249059056) (lf 7969885227341442498568) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 1089541) (lf 3440961) (lf 118757322850326) (lf 1089541)) (node (lf 10551960982613777399830) (lf 8855247886883911794712) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1728707) (lf 8855446056262632734764) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 1130504671606538262) (lf 7449944167) (lf 7449944167))) (node (node (lf 1006739467) (lf 3449251) (lf 134153707094086) (lf 1006739467)) (node (lf 1400875) (lf 8264916049926136627228) (lf 1400875) (lf 1400875)) (node (lf 1071978770662473870) (lf 8855392017465150701620) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13503584177088541573222) (lf 138005084799024) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 3288473609) (lf 6198790635077291409424) (lf 8560262128882793775160) (lf 3288473609)) (node (lf 62125695672337) (lf 94568603549726) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804250415303) (lf 963886874261880904) (lf 135804250415303) (lf 135804250415303)) (node (lf 134705476960436) (lf 9445363544462503018504) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 84023517546408279848181766) (lf 1143993478645547024) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 516147) (lf 1144006672784998440) (lf 516147) (lf 516147)) (node (lf 14832803997) (lf 1130481581190922252) (lf 14832803997) (lf 14832803997)) (node (lf 3178761) (lf 108861046964236) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1613957) (lf 3178833) (lf 8560172038198548529174) (lf 1613957)) (node (lf 12148121733) (lf 1080947480969347096) (lf 12148121733) (lf 12148121733)) (node (lf 12027664485213765386246) (lf 1144009971319881774) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040911015) (lf 12349300792) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017446539126980612) (lf 9664225296) (lf 135255903092846) (lf 81000834017446539126980612)) (node (lf 11068532865974057410602) (lf 9371756723147742019612) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 7718232147) (lf 139646432968758) (lf 7718232147) (lf 7718232147)) (node (lf 17114718439) (lf 972885282054144068) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161436819) (lf 7822122127965194256400) (lf 8560262136579375169606) (lf 14161436819)) (node (lf 64324987412501) (lf 954849988058726430) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332287348761) (lf 8265105231896812109908) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056427) (lf 91268592222216) (lf 2056427) (lf 2056427))) (node (node (lf 31337759301653) (lf 6420169582758764707864) (lf 31337759301653) (lf 31337759301653)) (node (lf 1400987) (lf 116559507521576) (lf 1400987) (lf 1400987)) (node (lf 1826975) (lf 1130512367516958732) (lf 1826975) (lf 1826975)) (node (lf 3211543) (lf 8560181039900245147660) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 140748629475366) (lf 13355786375)) (node (lf 96218610196615) (lf 8265105198911463276568) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259986953) (lf 1080959575597350958) (lf 57729259986953) (lf 57729259986953)) (node (lf 131957033582820) (lf 16846340214) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 25840603750411) (lf 11543273516) (lf 9445777892120896274470) (lf 25840603750411)) (node (lf 61026184060943) (lf 10469572636) (lf 61026184060943) (lf 61026184060943)) (node (lf 102762974726248130400632852) (lf 15033172022) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 70926084153393) (lf 1130522267014070342) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 83418980840616371656237060) (lf 756683907336044560) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 65424767508519) (lf 10603823134) (lf 65424767508519) (lf 65424767508519)) (node (lf 761931) (lf 698134917183275016) (lf 761931) (lf 761931)) (node (lf 9445881521099734106302) (lf 891787497708060680) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 101715094462601) (lf 7822131139562495524888) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685058205) (lf 98967589650476) (lf 12685058205) (lf 12685058205)) (node (lf 843843) (lf 85221681004558) (lf 843843) (lf 843843)) (node (lf 3490079) (lf 8560036925811680657422) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155655) (lf 3375413) (lf 135249863294996) (lf 155655)) (node (lf 10478164980977407000588) (lf 9371720692151699734552) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 96718788228421268288241712) (lf 954857684640301100) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7852564549) (lf 1130512368053829652) (lf 7852564549) (lf 7852564549))) (node (node (lf 92919001325703) (lf 3162479) (lf 108864805060676) (lf 92919001325703)) (node (lf 10920940896786848227366) (lf 756690503600504860) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 59928551661581) (lf 963869282075672628) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873069) (lf 107762541953072) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11745353871) (lf 1597516) (lf 1153052355081388080) (lf 11745353871)) (node (lf 26941189365777) (lf 6420223629252828135454) (lf 26941189365777) (lf 26941189365777)) (node (lf 65426915254355) (lf 1080981565829988416) (lf 65426915254355) (lf 65426915254355)) (node (lf 9224480056519836713138) (lf 1130537662458789992) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7822230218758660702340) (lf 98965710602256) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339638497305) (lf 8264925063722461151272) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510321749) (lf 1044920334828765192) (lf 6510321749) (lf 6510321749)) (node (lf 3162371) (lf 9445624753240890982408) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 140747555733526) (lf 1409392645)) (node (lf 999886538786652302) (lf 83567984427032) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 97926090784102505085681668) (lf 139649520484396) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986864231) (lf 1130522263792844822) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476787339) (lf 3391869) (lf 129756868477016) (lf 11476787339)) (node (lf 11745468587) (lf 783712101364776988) (lf 11745468587) (lf 11745468587)) (node (lf 7584096333) (lf 9371909858729212428340) (lf 7584096333) (lf 7584096333)) (node (lf 140203907735787) (lf 882806692436803640) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 79724123619464) (lf 684626311821590544) (lf 9445777902016500924472) (lf 79724123619464)) (node (lf 62126769446929) (lf 783713201413275678) (lf 62126769446929) (lf 62126769446929)) (node (lf 135804116066455) (lf 16107044936) (lf 135804116066455) (lf 135804116066455)) (node (lf 13798732086116386390102) (lf 639585917098639368) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 118208171548823) (lf 1143993478645612560) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564861) (lf 11274813480) (lf 1564861) (lf 1564861)) (node (lf 6510338079) (lf 1130485979237498892) (lf 6510338079) (lf 6510338079)) (node (lf 3326217) (lf 130851279847436) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617319431) (lf 3424597) (lf 8707754997987748134934) (lf 2617319431)) (node (lf 125356406538372) (lf 10201137176) (lf 125356406538372) (lf 125356406538372)) (node (lf 15503909063) (lf 1008901980485582894) (lf 15503909063) (lf 15503909063)) (node (lf 9076870068535266164902) (lf 16845930564) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321394720901) (lf 10200834072) (lf 828753594659766310) (lf 86321394720901)) (node (lf 11068532865974057410572) (lf 954848888547098652) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 16309215443) (lf 116553870311478) (lf 16309215443) (lf 16309215443)) (node (lf 9372026984762366017710) (lf 1062957274601717828) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 29139004465171) (lf 6346391609265000529936) (lf 9445777919608686968920) (lf 29139004465171)) (node (lf 16443154611) (lf 1144001175226859550) (lf 16443154611) (lf 16443154611)) (node (lf 48933972287513) (lf 8855446078252865290324) (lf 48933972287513) (lf 48933972287513)) (node (lf 1711438234930479164) (lf 108860778528776) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 48932092846103) (lf 702645109854011416) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548349) (lf 123156577386536) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450695256) (lf 1130531059214909452) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3424537) (lf 6789077437138304417806) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208417415) (lf 3490145) (lf 14496235568) (lf 11208417415)) (node (lf 126455515512999) (lf 8855446045267516456984) (lf 126455515512999) (lf 126455515512999)) (node (lf 57730333745221) (lf 8855392014166615818286) (lf 57730333745221) (lf 57730333745221)) (node (lf 131957033582760) (lf 882796796832153638) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 9961448974183116652550) (lf 12080144436) (lf 891813885987192880) (lf 9961448974183116652550)) (node (lf 91277957943850287122169894) (lf 1008892084881031196) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311307530389) (lf 17046683702) (lf 119311307530389) (lf 119311307530389)) (node (lf 141303419363565) (lf 1130533262130511942) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 99516339626131) (lf 774698305040252944) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633159703) (lf 8265105202209998159902) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827037) (lf 1130484879457419272) (lf 1827037) (lf 1827037)) (node (lf 2105473) (lf 1152996279987863560) (lf 2105473) (lf 2105473))) (node (node (lf 119307280490633) (lf 9371657641756916432920) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362592311) (lf 94563100704812) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 1130512367651176462) (lf 1892581) (lf 1892581)) (node (lf 3227943) (lf 1062927584633159694) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138821) (lf 3178809) (lf 9002839851673342902292) (lf 1138821)) (node (lf 846763051944411276) (lf 8264925054926368129048) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11806492703664571351088) (lf 11543347244) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1908965) (lf 1130533258775068692) (lf 1908965) (lf 1908965))) (node (node (lf 92919001391241) (lf 3342703) (lf 130855037943876) (lf 92919001391241)) (node (lf 101716168335497) (lf 9371702679952213475356) (lf 101716168335497) (lf 101716168335497)) (node (lf 16040681615) (lf 954862082686779444) (lf 16040681615) (lf 16040681615)) (node (lf 1080994218402152620) (lf 138003205521456) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 26939175854093) (lf 15033172003) (lf 7969876246530466807864) (lf 26939175854093)) (node (lf 62125695688745) (lf 6420241643651337650206) (lf 62125695688745) (lf 62125695688745)) (node (lf 65426780905495) (lf 15033172032) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852433461) (lf 1130534364192292972) (lf 7852433461) (lf 7852433461))) (node (node (lf 30238650343447) (lf 954842291477331984) (lf 30238650343447) (lf 30238650343447)) (node (lf 101716906541208) (lf 810740296735686696) (lf 101716906541208) (lf 101716906541208)) (node (lf 6241820749) (lf 1071941932593037320) (lf 6241820749) (lf 6241820749)) (node (lf 3227907) (lf 9076842994153359736840) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000343173) (lf 3260741) (lf 882787994900496406) (lf 10000343173)) (node (lf 319523) (lf 1080947480969265176) (lf 319523) (lf 319523)) (node (lf 125908377182341) (lf 95661807026222) (lf 125908377182341) (lf 125908377182341)) (node (lf 7986798631) (lf 1130534358420930582) (lf 7986798631) (lf 7986798631))) (node (node (lf 24740957888523) (lf 3506557) (lf 140751984918616) (lf 24740957888523)) (node (lf 15772016811) (lf 95667980976156) (lf 15772016811) (lf 15772016811)) (node (lf 6510157841) (lf 139650057355316) (lf 6510157841) (lf 6510157841)) (node (lf 16175194343) (lf 1044936279022436408) (lf 16175194343) (lf 16175194343))) (node (node (lf 1543675923) (lf 8264825971336519286800) (lf 9076689904751377694788) (lf 1543675923)) (node (lf 7717953587) (lf 95668115193886) (lf 7717953587) (lf 7717953587)) (node (lf 9076770979996205891734) (lf 1080981565829988428) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144050111280365782) (lf 7231790284410349322248) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 711652314142883974) (lf 1143993478645645328) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 2056381) (lf 1008898681950765096) (lf 2056381) (lf 2056381)) (node (lf 15101321431) (lf 1130494775330652172) (lf 15101321431) (lf 15101321431)) (node (lf 3162383) (lf 7231871351402665394188) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764852231) (lf 3408215) (lf 11140464678) (lf 4764852231)) (node (lf 30239724199943) (lf 1008889885857775640) (lf 30239724199943) (lf 30239724199943)) (node (lf 48933166964805) (lf 95662612480046) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282160193960349040712) (lf 16846094424) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 6346382602072256233604) (lf 10469531676) (lf 7231952430489609371686) (lf 6346382602072256233604)) (node (lf 15906349229) (lf 954848888547180572) (lf 15906349229) (lf 15906349229)) (node (lf 1744981) (lf 963886874261880886) (lf 1744981) (lf 1744981)) (node (lf 7584211049) (lf 1098986069003108379) (lf 7584211049) (lf 7584211049))) (node (node (lf 46731190542357) (lf 711647911062257680) (lf 9445840978799563292776) (lf 46731190542357)) (node (lf 16443187381) (lf 1008893184392560670) (lf 16443187381) (lf 16443187381)) (node (lf 119311441764505) (lf 123159664394326) (lf 119311441764505) (lf 119311441764505)) (node (lf 2089087) (lf 134149546344456) (lf 2089087) (lf 2089087))) (node (node (lf 48932092846089) (lf 9371648634557661675544) (lf 48932092846089) (lf 48932092846089)) (node (lf 532541) (lf 783720897457799212) (lf 532541) (lf 532541)) (node (lf 123709958095064) (lf 1098963530625744908) (lf 123709958095064) (lf 123709958095064)) (node (lf 3440925) (lf 101164599672846) (lf 3440925) (lf 3440925)))) (node (node (node (lf 22541666230281) (lf 3195235) (lf 16375513136) (lf 22541666230281)) (node (lf 1384489) (lf 9372026936926361485336) (lf 1384489) (lf 1384489)) (node (lf 5973286921) (lf 8855446057362144362542) (lf 5973286921) (lf 5973286921)) (node (lf 15906726059) (lf 1130522264866586662) (lf 15906726059) (lf 15906726059))) (node (node (lf 87420906365063) (lf 1597494) (lf 1153022668266995760) (lf 87420906365063)) (node (lf 105015105872015) (lf 8855392004271011168284) (lf 105015105872015) (lf 105015105872015)) (node (lf 134704738771141) (lf 589888) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507124990184) (lf 1130538759688732742) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 99516339658901) (lf 8855211853688846254096) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104703966975552176150) (lf 9371954882630858309662) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810587) (lf 747682759421771784) (lf 1810587) (lf 1810587)) (node (lf 70927023743073) (lf 8560117987306438590472) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 972861642219094152) (lf 92369177608216) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228309039) (lf 1080958476085542956) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 1130534357884059662) (lf 1925351) (lf 1925351)) (node (lf 3375405) (lf 8560181040999756775438) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 9445777882225291624468) (lf 1204359)) (node (lf 8117414155484147122316) (lf 810731499434704920) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 680003) (lf 9371900847131911159852) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 16845553686) (lf 16443547845) (lf 16443547845))) (node (node (lf 756688309476966532) (lf 3277173) (lf 118760544075846) (lf 756688309476966532)) (node (lf 15637881001) (lf 774704902110019612) (lf 15637881001) (lf 15637881001)) (node (lf 122059348295822) (lf 1008905279020564532) (lf 122059348295822) (lf 122059348295822)) (node (lf 1957999) (lf 138004547862576) (lf 1957999) (lf 1957999))) (node (node (lf 3288473615) (lf 17046683715) (lf 9445615772429915291704) (lf 3288473615)) (node (lf 35737416605737) (lf 774706002426953758) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311441748167) (lf 116553870311496) (lf 119311441748167) (lf 119311441748167)) (node (lf 134706416615636) (lf 1153059509825962102) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 47830836371475) (lf 79169937997840) (lf 47830836371475) (lf 47830836371475)) (node (lf 101716906541208) (lf 92363272142888) (lf 101716906541208) (lf 101716906541208)) (node (lf 6241755165) (lf 1107970729612066824) (lf 6241755165) (lf 6241755165)) (node (lf 3449251) (lf 91268860657676) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1155205) (lf 3227975) (lf 7969822184643240591382) (lf 1155205)) (node (lf 11611218053) (lf 83567984508952) (lf 11611218053) (lf 11611218053)) (node (lf 1026937276495052932) (lf 963865983540707374) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257863) (lf 11141341222) (lf 15638257863) (lf 15638257863))) (node (node (lf 42334217707533) (lf 3408255) (lf 140753058660456) (lf 42334217707533)) (node (lf 59926672416811) (lf 810733699934355484) (lf 59926672416811) (lf 59926672416811)) (node (lf 1513271052548505616) (lf 117653516058678) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 16175194287) (lf 1130537659237564472) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013707411) (lf 5829873768000938803216) (lf 8781695121958818873412) (lf 12013707411)) (node (lf 16308920467) (lf 98966650126366) (lf 16308920467) (lf 16308920467)) (node (lf 53332287348821) (lf 15033172044) (lf 53332287348821) (lf 53332287348821)) (node (lf 139654554501334) (lf 6124994647185017716744) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 963857191877664902) (lf 131951059927056) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 2056383) (lf 1008898681950797864) (lf 2056383) (lf 2056383)) (node (lf 1827031) (lf 1130504670935449612) (lf 1827031) (lf 1827031)) (node (lf 3178773) (lf 8707691942095406694412) (lf 3178773) (lf 3178773)))) (node (node (node (lf 79187223900077411688054791) (lf 3359067) (lf 118758396592166) (lf 79187223900077411688054791)) (node (lf 88859811120685952419553314) (lf 8265096191712208519192) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7047028807) (lf 11677532206) (lf 7047028807) (lf 7047028807)) (node (lf 13282160193960348811304) (lf 16846258284) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 774704907278172292) (lf 94562832187427) (lf 9445561719338782097446) (lf 774704907278172292)) (node (lf 26941189349415) (lf 10469507100) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327403610133) (lf 1080981565829988406) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129722695729) (lf 1107993270875504708) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 46732801187861) (lf 6420223621556246741008) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759956) (lf 10603790366) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1008925627905638552) (lf 131956428636256) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 14093889002892771967038) (lf 7305658325498614562824) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 10330573028832560971784) (lf 6641539518842936737816) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4094009373) (lf 810742495222071340) (lf 4094009373) (lf 4094009373)) (node (lf 140752589652184) (lf 698140415144149006) (lf 140752589652184) (lf 140752589652184)) (node (lf 3359007) (lf 135249460641806) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79790579942186610048679940) (lf 3342691) (lf 108863999754296) (lf 79790579942186610048679940)) (node (lf 31338833174537) (lf 711654507326717980) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663115) (lf 139649654702126) (lf 1663115) (lf 1663115)) (node (lf 7315742797) (lf 1130533259983028262) (lf 7315742797) (lf 7315742797))) (node (node (lf 10671497359) (lf 13086851144) (lf 1071964470836232240) (lf 10671497359)) (node (lf 855780147877691534) (lf 117658213859356) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470204565) (lf 131948912148544) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986913395) (lf 1130533263338471512) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136316053) (lf 783705504295010320) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953558581) (lf 6641602578033813061672) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826971) (lf 828747552714588168) (lf 1826971) (lf 1826971)) (node (lf 8657969217) (lf 8560172030501967134728) (lf 8657969217) (lf 8657969217))) (node (node (lf 972878684850651272) (lf 774702703086764056) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8523341871) (lf 954857684640202796) (lf 8523341871) (lf 8523341871)) (node (lf 1925315) (lf 10403086356) (lf 1925315) (lf 1925315)) (node (lf 3457327) (lf 9932505108) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 90117) (lf 3195187) (lf 127553281785876) (lf 90117)) (node (lf 1269907) (lf 8264916047727113371672) (lf 1269907) (lf 1269907)) (node (lf 139650795946142) (lf 94563100852268) (lf 139650795946142) (lf 139650795946142)) (node (lf 7047258181) (lf 882790749048438804) (lf 7047258181) (lf 7047258181))) (node (node (lf 79791760605869320014209028) (lf 3342697) (lf 134152767569976) (lf 79791760605869320014209028)) (node (lf 57727649128457) (lf 6346436651858344083484) (lf 57727649128457) (lf 57727649128457)) (node (lf 7315497029) (lf 12080037940) (lf 7315497029) (lf 7315497029)) (node (lf 7315693645) (lf 1130538757541249062) (lf 7315693645) (lf 7315693645))) (node (node (lf 96217938911367) (lf 139651063988296) (lf 1099005860212703280) (lf 96217938911367)) (node (lf 8781505959233624260750) (lf 131951865233436) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9003002017000365523092) (lf 14227767360) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880275) (lf 1130533264412213352) (lf 16577880275) (lf 16577880275))) (node (node (lf 6641530511650192507012) (lf 95667175669776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772715033) (lf 94569274638376) (lf 31339772715033) (lf 31339772715033)) (node (lf 1663131) (lf 1130512367248523272) (lf 1663131) (lf 1663131)) (node (lf 17249059040) (lf 8560181037701221892104) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 872488965) (lf 3473729) (lf 127553416003606) (lf 872488965)) (node (lf 10551960982613777399822) (lf 98966247473176) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1613893) (lf 123156845821996) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 882790749182656534) (lf 7986815079) (lf 7986815079))) (node (node (lf 9597722763) (lf 3187075) (lf 135253218738246) (lf 9597722763)) (node (lf 3154485291) (lf 8855211860285916020764) (lf 3154485291) (lf 3154485291)) (node (lf 6510190665) (lf 116560312827956) (lf 6510190665) (lf 6510190665)) (node (lf 13503521126143666995246) (lf 135250333057072) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 79724190736521) (lf 6346364587667236257808) (lf 8781623057767711047736) (lf 79724190736521)) (node (lf 35737416572945) (lf 9371720695450234617886) (lf 35737416572945) (lf 35737416572945)) (node (lf 119311441649815) (lf 14227767368) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 5534662808028219293704) (lf 2023543) (lf 2023543))) (node (node (lf 87421443301523) (lf 79169938063376) (lf 87421443301523) (lf 87421443301523)) (node (lf 516139) (lf 92363809095720) (lf 516139) (lf 516139)) (node (lf 123160135106716) (lf 698139315498287116) (lf 123160135106716) (lf 123160135106716)) (node (lf 3211529) (lf 118756651761676) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3211601) (lf 8707745990788493377558) (lf 1105927)) (node (lf 15369412781) (lf 10201071640) (lf 15369412781) (lf 15369412781)) (node (lf 12027736542807803314182) (lf 95662343979054) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781959) (lf 16845832248) (lf 16577781959) (lf 16577781959))) (node (node (lf 86321394720907) (lf 83566507876376) (lf 140753461313646) (lf 86321394720907)) (node (lf 11068532859376786292748) (lf 85766202376220) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14430150867) (lf 5100863542) (lf 14430150867) (lf 14430150867)) (node (lf 140203773452463) (lf 1130522266879852612) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7748434236364146507923) (lf 85771570872336) (lf 9445705852119044259910) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 1008893184392478750) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106505241) (lf 8855401042256591503444) (lf 48934106505241) (lf 48934106505241)) (node (lf 8658002029) (lf 9127198728) (lf 8658002029) (lf 8658002029))) (node (node (lf 48929945346069) (lf 702645108377616408) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056363) (lf 117659019165736) (lf 2056363) (lf 2056363)) (node (lf 17114587295) (lf 972862741059141644) (lf 17114587295) (lf 17114587295)) (node (lf 3277079) (lf 8560262104693537964044) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10134610055) (lf 3375457) (lf 12348489776) (lf 10134610055)) (node (lf 127005338443943) (lf 8855401009271242670104) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973286981) (lf 11677564974) (lf 5973286981) (lf 5973286981)) (node (lf 1080992019110461608) (lf 91269867372582) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 25840603750407) (lf 107214061240366) (lf 9445804913718660546598) (lf 25840603750407)) (node (lf 61026049810447) (lf 1144000075715379228) (lf 61026049810447) (lf 61026049810447)) (node (lf 102762974726248130400518164) (lf 1144037459110920246) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584161841) (lf 1044943975603830854) (lf 7584161841) (lf 7584161841))) (node (node (lf 86321931657363) (lf 8855193839290336739344) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424767508503) (lf 1144001175227039774) (lf 65424767508503) (lf 65424767508503)) (node (lf 778267) (lf 1130480481410842632) (lf 778267) (lf 778267)) (node (lf 9445881521099733975230) (lf 972852292208689160) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 119307280507017) (lf 8264852997332330070040) (lf 119307280507017) (lf 119307280507017)) (node (lf 12684992669) (lf 9371756731943835041836) (lf 12684992669) (lf 12684992669)) (node (lf 843811) (lf 1130504671069667342) (lf 843811) (lf 843811)) (node (lf 3522847) (lf 9076545759876487626766) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 548871) (lf 3424565) (lf 140747421515796) (lf 548871)) (node (lf 10478164998020038606868) (lf 6641611576436974796824) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11806492703664705601592) (lf 963864884029259820) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906709733) (lf 972862741596012564) (lf 15906709733) (lf 15906709733))) (node (node (lf 84122371432581) (lf 3211631) (lf 118760409858116) (lf 84122371432581)) (node (lf 12416524455) (lf 7822176177757792567324) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939107644646129676) (lf 1008905279020466228) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057823917) (lf 138001863180336) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 6420178585566483398790) (lf 14227767331) (lf 1153055653616320560) (lf 6420178585566483398790)) (node (lf 62125695688749) (lf 756691602441043998) (lf 62125695688749) (lf 62125695688749)) (node (lf 65426915254343) (lf 14362001472) (lf 65426915254343) (lf 65426915254343)) (node (lf 2007157) (lf 1130538761970434152) (lf 2007157) (lf 2007157))) (node (node (lf 7822230220957683957892) (lf 79169132609552) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953443865) (lf 8855220874082240544808) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510321741) (lf 1130531058946473992) (lf 6510321741) (lf 6510321741)) (node (lf 3187075) (lf 8560262102494514708488) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 747680004737122326) (lf 4630618117)) (node (lf 999903581552459926) (lf 954846689523843096) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926681079912863791333380) (lf 810743595270570030) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927751) (lf 1044920335768289302) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624270987) (lf 3416479) (lf 130856380121176) (lf 13624270987)) (node (lf 11611234443) (lf 7895990175650529263644) (lf 11611234443) (lf 11611234443)) (node (lf 6510190609) (lf 123157382692916) (lf 6510190609) (lf 6510190609)) (node (lf 16175194347) (lf 1130511270958104632) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731948684) (lf 684626312492679184) (lf 9003083065844430651448) (lf 9731948684)) (node (lf 91882494582086001678942224) (lf 783713201681711134) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076798002144061571270) (lf 17046683720) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13798700558169410289718) (lf 8559928836122088685576) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118207768879239) (lf 954842291477512208) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548467) (lf 1144006672785080360) (lf 1548467) (lf 1548467)) (node (lf 8523604055) (lf 10403020812) (lf 8523604055) (lf 8523604055)) (node (lf 3178765) (lf 134149814779916) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764803079) (lf 3490133) (lf 8781623039076013375510) (lf 4764803079)) (node (lf 125356406571140) (lf 1143997876692123672) (lf 125356406571140) (lf 125356406571140)) (node (lf 14430036103) (lf 1080959575597252654) (lf 14430036103) (lf 14430036103)) (node (lf 1908841) (lf 13288824902) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743109) (lf 10201096216) (lf 882796790993518630) (lf 95117487743109)) (node (lf 11611234445) (lf 10469425180) (lf 11611234445) (lf 11611234445)) (node (lf 14430134419) (lf 117653516156982) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 1130533261996294212) (lf 1974385) (lf 1974385))) (node (node (lf 46731190509587) (lf 6420178585559972954128) (lf 9445840970003470270552) (lf 46731190509587)) (node (lf 134702322573461) (lf 86866250956830) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332287234073) (lf 123159530176596) (lf 53332287234073) (lf 53332287234073)) (node (lf 1711438234930348092) (lf 118756383326216) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 31337759285257) (lf 8264843990133075312664) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575925) (lf 9371954888128416448552) (lf 4362575925) (lf 4362575925)) (node (lf 141302345490649) (lf 1062934733606715404) (lf 141302345490649) (lf 141302345490649)) (node (lf 3490073) (lf 9076473702282449567758) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 15570108464) (lf 13355901063)) (node (lf 1035923583082487942) (lf 123155503644696) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 48933166948361) (lf 116559910174766) (lf 48933166948361) (lf 48933166948361)) (node (lf 131957033566376) (lf 1130511269750145062) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 87420906365067) (lf 13086752822) (lf 972878680487821360) (lf 87420906365067)) (node (lf 91277957943850287122169870) (lf 10469605404) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 117112149942421) (lf 5100863552) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419363561) (lf 1071965573368102982) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 117108525670547) (lf 774698305577123856) (lf 117108525670547) (lf 117108525670547)) (node (lf 93694038668630720082395158) (lf 117658348077086) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810643) (lf 1130485978969063432) (lf 1810643) (lf 1810643)) (node (lf 8658083953) (lf 7231952413996934955016) (lf 8658083953) (lf 8658083953))) (node (node (lf 119309428007061) (lf 6641584554839210524696) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362592303) (lf 954857684640120876) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 1044920335231418382) (lf 1925349) (lf 1925349)) (node (lf 3309863) (lf 1152999578522746894) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3211577) (lf 7305793440084505690132) (lf 1204357)) (node (lf 990878240020267148) (lf 8855220865286147522584) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 565315) (lf 1144008871808434220) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 1130534358286712852) (lf 16443613413) (lf 16443613413))) (node (node (lf 6198790635083801870468) (lf 3482023) (lf 134153572876356) (lf 6198790635083801870468)) (node (lf 128105521160359) (lf 6420241642551826022428) (lf 128105521160359) (lf 128105521160359)) (node (lf 14966907023) (lf 1080962874132201524) (lf 14966907023) (lf 14966907023)) (node (lf 131957302050988) (lf 127553751547952) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 1140973581) (lf 15033172035) (lf 8560172056890246201400) (lf 1140973581)) (node (lf 35737416622097) (lf 6641602572536254922782) (lf 35737416622097) (lf 35737416622097)) (node (lf 103367511432038939215151174) (lf 1144037459110920256) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13724904574675183108148) (lf 1130537662727225452) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 47830836387863) (lf 9664118800) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416614568) (lf 7822230227550390878248) (lf 12416614568) (lf 12416614568)) (node (lf 761941) (lf 1130534357481406472) (lf 761941) (lf 761941)) (node (lf 3260675) (lf 9445777875628221857800) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1122437) (lf 3342661) (lf 1107967979624464406) (lf 1122437)) (node (lf 352291) (lf 10200989720) (lf 352291) (lf 352291)) (node (lf 125358554259650) (lf 95662343897134) (lf 125358554259650) (lf 125358554259650)) (node (lf 6912794663) (lf 1098963531296833558) (lf 6912794663) (lf 6912794663))) (node (node (lf 42333143932939) (lf 3539325) (lf 129757942218856) (lf 42333143932939)) (node (lf 15771984011) (lf 9371729701549977747484) (lf 15771984011) (lf 15771984011)) (node (lf 7583899665) (lf 4832362550) (lf 7583899665) (lf 7583899665)) (node (lf 132507192058031) (lf 1130531062167699512) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3422724115) (lf 8855121781696298680336) (lf 8560262135479863541828) (lf 3422724115)) (node (lf 92487031301390908245950482) (lf 810734799177547806) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798002144061472918) (lf 14362001484) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139654554599654) (lf 7305577260705321746440) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 7895918115861830975622) (lf 116557896908816) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564851) (lf 1080956277062434856) (lf 1564851) (lf 1564851)) (node (lf 1843423) (lf 85221546786828) (lf 1843423) (lf 1843423)) (node (lf 3211535) (lf 7969741114352389636108) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2617434119) (lf 3424599) (lf 101166210285606) (lf 2617434119)) (node (lf 56628540203047) (lf 1080947480969445400) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259987013) (lf 954858784151896110) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960349040680) (lf 15570526312) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 702640716170477700) (lf 10603749406) (lf 7305739406784581795878) (lf 702640716170477700)) (node (lf 15906218125) (lf 963856087936139292) (lf 15906218125) (lf 15906218125)) (node (lf 64327135158293) (lf 14227767350) (lf 64327135158293) (lf 64327135158293)) (node (lf 62129856913457) (lf 1098986071620747332) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46732801155093) (lf 7822131135164449013776) (lf 9445804952201567518828) (lf 46732801155093)) (node (lf 134702591025301) (lf 1080950779504230430) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709622509721) (lf 131955757547606) (lf 123709622509721) (lf 123709622509721)) (node (lf 70927023792239) (lf 135249057988616) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 10330428896601853558792) (lf 6198817661073102192664) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4094074925) (lf 8264925065921484406828) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214564942040) (lf 1130537656284774412) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3473693) (lf 118756785979406) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40133852274697) (lf 3228003) (lf 16509747248) (lf 40133852274697)) (node (lf 31339370061863) (lf 139648178307096) (lf 31339370061863) (lf 31339370061863)) (node (lf 7047028745) (lf 123156980039726) (lf 7047028745) (lf 7047028745)) (node (lf 16040943787) (lf 1044926383417786406) (lf 16040943787) (lf 16040943787))) (node (node (lf 96216999387271) (lf 548928) (lf 891820483057057840) (lf 96216999387271)) (node (lf 131404458746023) (lf 116558702215196) (lf 131404458746023) (lf 131404458746023)) (node (lf 119311307415701) (lf 116553870311488) (lf 119311307415701) (lf 119311307415701)) (node (lf 140753663541484) (lf 1153059506604736582) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 117108525703317) (lf 94567664025616) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123407757334) (lf 131951999451166) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827027) (lf 1130494775062216712) (lf 1827027) (lf 1827027)) (node (lf 70927023743041) (lf 8707691939896383438856) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 972878684850667668) (lf 9371702677753190219800) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4228309023) (lf 11543167020) (lf 4228309023) (lf 4228309023)) (node (lf 1990887) (lf 1098963530759962638) (lf 1990887) (lf 1990887)) (node (lf 3391789) (lf 8560262105793049591822) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 101165136543766) (lf 1597575)) (node (lf 1302559) (lf 810731500105793560) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 8855401020266358947884) (lf 1614019) (lf 1614019)) (node (lf 2007269) (lf 1130494776001740822) (lf 2007269) (lf 2007269))) (node (node (lf 756688309946753158) (lf 3162487) (lf 127556637229126) (lf 756688309946753158)) (node (lf 15637749897) (lf 774704902646890524) (lf 15637749897) (lf 15637749897)) (node (lf 130855441318030) (lf 1080962874132234292) (lf 130855441318030) (lf 130855441318030)) (node (lf 69826572574767) (lf 130852286480432) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 26939175837705) (lf 17047249022) (lf 7969885253729721565240) (lf 26939175837705)) (node (lf 26941055115281) (lf 7822194193255813709854) (lf 26941055115281) (lf 26941055115281)) (node (lf 119311441748119) (lf 131948912148552) (lf 119311441748119) (lf 119311441748119)) (node (lf 134706416615604) (lf 76974940848136) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 47832447049751) (lf 954842291477413904) (lf 47832447049751) (lf 47832447049751)) (node (lf 516157) (lf 92363809013800) (lf 516157) (lf 516157)) (node (lf 761885) (lf 1130538755527983112) (lf 761885) (lf 761885)) (node (lf 3514795) (lf 9395634188) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 3293511) (lf 8560117995003019984918) (lf 13221601413)) (node (lf 15369347241) (lf 954846689523925016) (lf 15369347241) (lf 15369347241)) (node (lf 1630279) (lf 1008901980485500974) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 16845684774) (lf 15638257831) (lf 15638257831))) (node (node (lf 24740957888517) (lf 3441023) (lf 134156257230956) (lf 24740957888517)) (node (lf 59926403964941) (lf 7896017197248293535772) (lf 59926403964941) (lf 59926403964941)) (node (lf 1513271053890682896) (lf 123151745286198) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 17114718443) (lf 1130538758749208632) (lf 17114718443) (lf 17114718443))) (node (node (lf 14161191059) (lf 6641530507245635469328) (lf 9076843027138708570180) (lf 14161191059)) (node (lf 133052988022930) (lf 86865714003998) (lf 133052988022930) (lf 133052988022930)) (node (lf 48934106603593) (lf 1144037459110920268) (lf 48934106603593) (lf 48934106603593)) (node (lf 1144050111280365782) (lf 675614714117668872) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 963857191810515078) (lf 139647641436176) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1466539) (lf 1080956277062467624) (lf 1466539) (lf 1466539)) (node (lf 17114587351) (lf 882790748511567884) (lf 17114587351) (lf 17114587351)) (node (lf 3195157) (lf 7305793435686459179020) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 127554489745446) (lf 9597689991)) (node (lf 88859811084653856798556166) (lf 8855392002071987912728) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528713) (lf 954858784151928878) (lf 4899528713) (lf 4899528713)) (node (lf 13282160193960214593576) (lf 16846274670) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 774704907479523460) (lf 107213927055404) (lf 8560172046994641551398) (lf 774704907479523460)) (node (lf 26941189349391) (lf 85767007830044) (lf 26941189349391) (lf 26941189349391)) (node (lf 64327135043605) (lf 14362001462) (lf 64327135043605) (lf 64327135043605)) (node (lf 8657969261) (lf 1130538759554515012) (lf 8657969261) (lf 8657969261))) (node (node (lf 83417800140907063963435012) (lf 756683905859649552) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772796967) (lf 954849988058906654) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311374647448) (lf 9372026976508780085344) (lf 119311374647448) (lf 119311374647448)) (node (lf 141304358953199) (lf 9445480638052814864392) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 84122774184073) (lf 711652307632373784) (lf 84122774184073) (lf 84122774184073)) (node (lf 499757) (lf 810742496027377708) (lf 499757) (lf 499757)) (node (lf 843877) (lf 1130485979371716622) (lf 843877) (lf 843877)) (node (lf 3408159) (lf 140747018862606) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79791760533807327459983364) (lf 3178857) (lf 118759604551736) (lf 79791760533807327459983364)) (node (lf 57728185999399) (lf 711654507863588892) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772246155) (lf 98960341909556) (lf 15772246155) (lf 15772246155)) (node (lf 7315742765) (lf 1071947981182058534) (lf 7315742765) (lf 7315742765))) (node (node (lf 11745239183) (lf 117660831105096) (lf 1044943972181000240) (lf 11745239183)) (node (lf 1071961176664260774) (lf 9371909845535072895004) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002018649834406084) (lf 622656) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852679219) (lf 1130534362850115672) (lf 7852679219) (lf 7852679219))) (node (node (lf 99516339626117) (lf 783705504831881232) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772813353) (lf 774711499179786280) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728715) (lf 1130504670667014152) (lf 1728715) (lf 1728715)) (node (lf 8657838145) (lf 9002893888271801679880) (lf 8657838145) (lf 8657838145))) (node (node (lf 237595) (lf 774702703623634968) (lf 237595) (lf 237595)) (node (lf 8523341855) (lf 963864884029161516) (lf 8523341855) (lf 8523341855)) (node (lf 1990851) (lf 747682760227078164) (lf 1990851) (lf 1990851)) (node (lf 3506479) (lf 101165002326036) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 155653) (lf 3277107) (lf 129752305074196) (lf 155653)) (node (lf 1269899) (lf 8855211858086892765208) (lf 1269899) (lf 1269899)) (node (lf 70922862534705) (lf 1080958476085690412) (lf 70922862534705) (lf 70922862534705)) (node (lf 7852630117) (lf 1130511268542185492) (lf 7852630117) (lf 7852630117))) (node (node (lf 84122371432583) (lf 3178861) (lf 135252279214136) (lf 84122371432583)) (node (lf 57728185999369) (lf 6641584557038233780252) (lf 57728185999369) (lf 57728185999369)) (node (lf 5167947789) (lf 1144013269854765108) (lf 5167947789) (lf 5167947789)) (node (lf 7315497005) (lf 101165472088112) (lf 7315497005) (lf 7315497005))) (node (node (lf 10671480967) (lf 622627) (lf 1153049056546455600) (lf 10671480967)) (node (lf 26941189365801) (lf 139648446742556) (lf 26941189365801) (lf 26941189365801)) (node (lf 9003002018649834291348) (lf 1144030862041055296) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577880243) (lf 1071984265065775208) (lf 16577880243) (lf 16577880243))) (node (node (lf 7822122132367603810436) (lf 810727102059282448) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953542185) (lf 783718698434543656) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956932425629850) (lf 972862740790706184) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304291786976) (lf 9002902895471056437256) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 1409359877) (lf 3506497) (lf 134150485868566) (lf 1409359877)) (node (lf 105014031999119) (lf 9371756720948718764056) (lf 105014031999119) (lf 105014031999119)) (node (lf 46734412161093) (lf 9371954890327439704108) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274567) (lf 1130511268676403222) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476770955) (lf 3219847) (lf 140750776959046) (lf 11476770955)) (node (lf 3020251147) (lf 94568469331996) (lf 3020251147) (lf 3020251147)) (node (lf 7583932489) (lf 8855401024664405458996) (lf 7583932489) (lf 7583932489)) (node (lf 13503584177088541573166) (lf 138005219033136) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 79724123619464) (lf 6420151563962208682000) (lf 9076770962947600744504) (lf 79724123619464)) (node (lf 62126769446953) (lf 783713200205316126) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804250415255) (lf 14362001480) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826975162455) (lf 78074452492296) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 118207768879251) (lf 1080943082922901520) (lf 118207768879251) (lf 118207768879251)) (node (lf 417835) (lf 1008898681950699560) (lf 417835) (lf 417835)) (node (lf 6510338135) (lf 1130484879725854732) (lf 6510338135) (lf 6510338135)) (node (lf 3260681) (lf 127552744914956) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1006706695) (lf 3244369) (lf 9002893895968383074326) (lf 1006706695)) (node (lf 98967590600836) (lf 1143997876692058136) (lf 98967590600836) (lf 98967590600836)) (node (lf 98531217821732469624815622) (lf 954858784151830574) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 13153894427) (lf 16577781927) (lf 16577781927))) (node (node (lf 95117487743115) (lf 83567178965016) (lf 135256305746036) (lf 95117487743115)) (node (lf 90673421238059478307651596) (lf 85766739247132) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16309199059) (lf 123151745351734) (lf 16309199059) (lf 16309199059)) (node (lf 16040911023) (lf 1044942876092203076) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 9371648630159615164432) (lf 8707908146763358076998) (lf 1220629)) (node (lf 11363716799950966136882) (lf 1080950779504148510) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 53332287332425) (lf 117661971955796) (lf 53332287332425) (lf 53332287332425)) (node (lf 8658001981) (lf 101164197019656) (lf 8658001981) (lf 8658001981))) (node (node (lf 31337759301641) (lf 702645109048705048) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056347) (lf 9371909852132142661672) (lf 2056347) (lf 2056347)) (node (lf 1843297) (lf 1130522263121756172) (lf 1843297) (lf 1843297)) (node (lf 3326231) (lf 8707836057283482812428) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 13153894448) (lf 11208351879)) (node (lf 127005338427527) (lf 117657945423896) (lf 127005338427527) (lf 127005338427527)) (node (lf 7047028805) (lf 1144009971320061998) (lf 7047028805) (lf 7047028805)) (node (lf 1080992019110461608) (lf 137999849750566) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 81604190059559036492267526) (lf 107214061273134) (lf 9445831935316424818726) (lf 81604190059559036492267526)) (node (lf 61026049777679) (lf 954848888547278876) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311307530437) (lf 16107044918) (lf 119311307530437) (lf 119311307530437)) (node (lf 8657969201) (lf 1130531063107223622) (lf 8657969201) (lf 8657969201))) (node (node (lf 99516071190675) (lf 92368640737296) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633258023) (lf 8265096195010743402526) (lf 65424633258023) (lf 65424633258023)) (node (lf 680011) (lf 1130481580922486792) (lf 680011) (lf 680011)) (node (lf 9445881521099197104318) (lf 1044909887320358920) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 119309428007063) (lf 8855148807692109463576) (lf 119309428007063) (lf 119309428007063)) (node (lf 103915929829532) (lf 94562295398444) (lf 103915929829532) (lf 103915929829532)) (node (lf 942187) (lf 882790748645785614) (lf 942187) (lf 942187)) (node (lf 3162407) (lf 9445480641351349747726) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 7231952420594004721684) (lf 77978150488493595035746308)) (node (lf 10478164998020038606860) (lf 783709901670432792) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 11806492703664705601584) (lf 1008900880974053420) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 16443580645) (lf 1044920335634071572) (lf 16443580645) (lf 16443580645))) (node (node (lf 92918464454789) (lf 3244399) (lf 127556503011396) (lf 92918464454789)) (node (lf 11342766217) (lf 8264898035527627112476) (lf 11342766217) (lf 11342766217)) (node (lf 16040681671) (lf 12080119860) (lf 16040681671) (lf 16040681671)) (node (lf 131957302051044) (lf 108862053597232) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1187857) (lf 14227767363) (lf 1153056753127964720) (lf 1187857)) (node (lf 35737416622121) (lf 756691603112132638) (lf 35737416622121) (lf 35737416622121)) (node (lf 48934106488855) (lf 1144031961552699456) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852679253) (lf 1153059508886437992) (lf 7852679253) (lf 7852679253))) (node (node (lf 7822230220957885309060) (lf 79169669480464) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11511025036863824265240) (lf 95668786282536) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 794717) (lf 1062934733338279944) (lf 794717) (lf 794717)) (node (lf 3195139) (lf 8707836055084459556872) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 7305658333195195957270) (lf 4630683653)) (node (lf 999903581552459918) (lf 963853888912801816) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 97926681115941660810297348) (lf 8855247898978539700270) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 1130531059885998102) (lf 7449927719) (lf 7449927719))) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 134154915053656) (lf 7453250302387237781643)) (node (lf 15772000427) (lf 8264925057125391384604) (lf 15772000427) (lf 15772000427)) (node (lf 7583932433) (lf 9371954894725486215220) (lf 7583932433) (lf 7583932433)) (node (lf 132507192090799) (lf 1130512370469748792) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9731948680) (lf 684626313029550096) (lf 8707755023276515573828) (lf 9731948680)) (node (lf 3691421747) (lf 7895990176750040891422) (lf 3691421747) (lf 3691421747)) (node (lf 8191327264458147414166) (lf 14227767372) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310421719) (lf 81372987424776) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 118208171532435) (lf 1080943082922934288) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548459) (lf 92364077596712) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 16845471756) (lf 6376054815) (lf 6376054815)) (node (lf 3195149) (lf 135249326424076) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1543626759) (lf 3539285) (lf 9445777883324803252246) (lf 1543626759)) (node (lf 1368103) (lf 954846689524023320) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 11677466670) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 57731139051561) (lf 16845946950) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 95118293082253) (lf 878297595318222876) (lf 1107976775717486630) (lf 95118293082253)) (node (lf 15906218155) (lf 1144000075715231772) (lf 15906218155) (lf 15906218155)) (node (lf 16309182611) (lf 622646) (lf 16309182611) (lf 16309182611)) (node (lf 7584211053) (lf 1071964473856475204) (lf 7584211053) (lf 7584211053))) (node (node (lf 15944596496389) (lf 711647909585862672) (lf 8781713156148537688168) (lf 15944596496389)) (node (lf 12685090997) (lf 86866519392286) (lf 12685090997) (lf 12685090997)) (node (lf 12691760790363645214744) (lf 131955623329876) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1711438234393477180) (lf 127552476479496) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 48929945329673) (lf 8855139800492854706200) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362575917) (lf 131952670539816) (lf 4362575917) (lf 4362575917)) (node (lf 141302345474265) (lf 1071941932861472780) (lf 141302345474265) (lf 141302345474265)) (node (lf 3375389) (lf 91268994875406) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13356032135) (lf 3539297) (lf 15838576688) (lf 13356032135)) (node (lf 126455112851590) (lf 9371954879332323426328) (lf 126455112851590) (lf 126455112851590)) (node (lf 57729259970569) (lf 117659421818926) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 891803996086911014) (lf 7449976939) (lf 7449976939))) (node (node (lf 96216999387275) (lf 13086818358) (lf 1098979471933243440) (lf 96216999387275)) (node (lf 96218744414351) (lf 1144000075715411996) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007239381) (lf 117653516124224) (lf 134705007239381) (lf 134705007239381)) (node (lf 141303419347177) (lf 1130534361642156102) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 117110136283283) (lf 774698305845559312) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407855654) (lf 9371909846634584522782) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810635) (lf 10402988040) (lf 1810635) (lf 1810635)) (node (lf 8658083937) (lf 7305739390291907379208) (lf 8658083937) (lf 8658083937))) (node (node (lf 119309428007049) (lf 756688303906160664) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362592287) (lf 963864884029079596) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 1130531059349127182) (lf 1990885) (lf 1990885)) (node (lf 3326247) (lf 9076626824669780443150) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 8560172037099036901396) (lf 1597573)) (node (lf 990895282651873428) (lf 95667712540696) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 581699) (lf 7896161321232462676012) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 1130538756333289492) (lf 15906676933) (lf 15906676933))) (node (node (lf 684626317392527492) (lf 3178869) (lf 135253084520516) (lf 684626317392527492)) (node (lf 128104447402121) (lf 6641602571436743295004) (lf 128104447402121) (lf 128104447402121)) (node (lf 16040648847) (lf 12080185396) (lf 16040648847) (lf 16040648847)) (node (lf 130307833233580) (lf 138004279394352) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 26939175854089) (lf 15033983072) (lf 8707746009480191049784) (lf 26939175854089)) (node (lf 62126769446959) (lf 774706000950558750) (lf 62126769446959) (lf 62126769446959)) (node (lf 103366625961301253300994070) (lf 16107044928) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 134706483601589) (lf 1130537662861443182) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 47832447000599) (lf 1143993478645465104) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416614552) (lf 8264952085320225423400) (lf 12416614552) (lf 12416614552)) (node (lf 6241820701) (lf 1098963530357309448) (lf 6241820701) (lf 6241820701)) (node (lf 3293443) (lf 9445840926023005159432) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221568645) (lf 3162439) (lf 7231952421693516349462) (lf 13221568645)) (node (lf 417827) (lf 1143997876691976216) (lf 417827) (lf 417827)) (node (lf 116561454579844) (lf 95662612332590) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040927463) (lf 1130537656955863062) (lf 16040927463) (lf 16040927463))) (node (node (lf 24740957921293) (lf 3359103) (lf 134155988795496) (lf 24740957921293)) (node (lf 1053937981860438154) (lf 810733698457960476) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7584096273) (lf 5100798006) (lf 7584096273) (lf 7584096273)) (node (lf 17114734831) (lf 1130533261190987832) (lf 17114734831) (lf 17114734831))) (node (node (lf 3422740499) (lf 83572547584016) (lf 8707836088069808390212) (lf 3422740499)) (node (lf 12148170899) (lf 810734799445983262) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 1144031961552699468) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139654554599638) (lf 8559955857719852957704) (lf 139654554599638) (lf 139654554599638))) (node (node (lf 963857191877664914) (lf 117657408552976) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1564843) (lf 11274879016) (lf 1564843) (lf 1564843)) (node (lf 17114603743) (lf 137998104920076) (lf 17114603743) (lf 17114603743)) (node (lf 3244303) (lf 1152998479011119116) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764917767) (lf 3490135) (lf 107763280150566) (lf 4764917767)) (node (lf 56628003266567) (lf 10201169944) (lf 56628003266567) (lf 56628003266567)) (node (lf 40136939708425) (lf 1008901980485648430) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807456308923179341512744) (lf 16846225512) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 774698310208405636) (lf 107213658587176) (lf 7969822193439333613606) (lf 774698310208405636)) (node (lf 1062952877763674252) (lf 1008892084880932892) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327403610181) (lf 1144030862041055286) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584210993) (lf 1130537660042870852) (lf 7584210993) (lf 7584210993))) (node (node (lf 29139004465157) (lf 86871082516496) (lf 9445840985396633059444) (lf 29139004465157)) (node (lf 134702859460757) (lf 10603724830) (lf 134702859460757) (lf 134702859460757)) (node (lf 123709622493337) (lf 9372026971011221946454) (lf 123709622493337) (lf 123709622493337)) (node (lf 14093889002893308969022) (lf 140746616209416) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 10330573028832560988180) (lf 6346391613663047041048) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4094074909) (lf 8855220876281263800364) (lf 4094074909) (lf 4094074909)) (node (lf 140752589668572) (lf 1107970729880502284) (lf 140752589668572) (lf 140752589668572)) (node (lf 3490077) (lf 129751902421006) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40134926016521) (lf 3260771) (lf 17180917808) (lf 40134926016521)) (node (lf 26940786663433) (lf 6346391615862070296604) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663051) (lf 9371954891426951331886) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 1130531060959739942) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731956871) (lf 1597504) (lf 972885277557686320) (lf 9731956871)) (node (lf 131403384938639) (lf 9371900838335818137628) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704738771093) (lf 117653516156992) (lf 134704738771093) (lf 134704738771093)) (node (lf 140753663541480) (lf 1044953871208480856) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 99516071190661) (lf 9371720687753653223440) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730988573316399126) (lf 139648580960286) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827019) (lf 85221278351368) (lf 1827019) (lf 1827019)) (node (lf 70927023611969) (lf 9445561702846107680776) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 7969822186296669536392) (lf 6420241640352802766872) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8523341879) (lf 1144008871808253996) (lf 8523341879) (lf 8523341879)) (node (lf 1892547) (lf 1107970730014720014) (lf 1892547) (lf 1892547)) (node (lf 3457325) (lf 9445804900524521013262) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 107762206408726) (lf 1204363)) (node (lf 10551816850382935736334) (lf 810731500642664472) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1630403) (lf 117659287601196) (lf 1630403) (lf 1630403)) (node (lf 1876165) (lf 85222217875478) (lf 1876165) (lf 1876165))) (node (node (lf 756688309946753156) (lf 3252619) (lf 129755660517446) (lf 756688309946753156)) (node (lf 128105521160329) (lf 774704902915325980) (lf 128105521160329) (lf 128105521160329)) (node (lf 130856783528078) (lf 12080218164) (lf 130856783528078) (lf 130856783528078)) (node (lf 69826438324271) (lf 138004682096688) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1140957193) (lf 5756068777307456864272) (lf 9076689898154307928120) (lf 1140957193)) (node (lf 35737416605713) (lf 7895981169550786134046) (lf 35737416605713) (lf 35737416605713)) (node (lf 122610110881991) (lf 622664) (lf 122610110881991) (lf 122610110881991)) (node (lf 134706416484532) (lf 7231754255613330292744) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 84023517546408279848181778) (lf 1080943082922835984) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 499763) (lf 1008898681950617640) (lf 499763) (lf 499763)) (node (lf 15101305045) (lf 1153006725885853704) (lf 15101305045) (lf 15101305045)) (node (lf 3547567) (lf 101164465455116) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1220741) (lf 3342663) (lf 9076626829067826954262) (lf 1220741)) (node (lf 12148088965) (lf 963853888912883736) (lf 12148088965) (lf 12148088965)) (node (lf 56630687883271) (lf 1080959575597170734) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577847527) (lf 1269808) (lf 16577847527) (lf 16577847527))) (node (node (lf 42333143932933) (lf 3506559) (lf 135255768875116) (lf 42333143932933)) (node (lf 59926672416781) (lf 8264952078723155656732) (lf 59926672416781) (lf 59926672416781)) (node (lf 12396716473472743178256) (lf 131948912050230) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 140203773485231) (lf 891820488761327684) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12013723795) (lf 702640711002193936) (lf 9445777908613570691140) (lf 12013723795)) (node (lf 1482805) (lf 86866250874910) (lf 1482805) (lf 1482805)) (node (lf 48934106603545) (lf 16107044940) (lf 48934106603545) (lf 48934106603545)) (node (lf 2089211) (lf 7231799291609604079624) (lf 2089211) (lf 2089211))) (node (node (lf 1253401) (lf 5829873772398985314328) (lf 1253401) (lf 1253401)) (node (lf 1466523) (lf 11274911784) (lf 1466523) (lf 1466523)) (node (lf 14967038111) (lf 1130511268005314572) (lf 14967038111) (lf 14967038111)) (node (lf 3227925) (lf 7969876222341210996748) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10134560903) (lf 3490139) (lf 130853024677926) (lf 10134560903)) (node (lf 88859811120682653817520134) (lf 116558433779736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333745223) (lf 963865983540887598) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789404841) (lf 16846323828) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1171471) (lf 1080958476085461027) (lf 9076689888258703278118) (lf 1171471)) (node (lf 26941189316623) (lf 954848888547246108) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974726248130400632900) (lf 1144031961552699446) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584194609) (lf 1153029267149291588) (lf 7584194609) (lf 7584194609))) (node (node (lf 83418980840616371656237074) (lf 756683906530738192) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 31339772796951) (lf 963857187447865374) (lf 31339772796951) (lf 31339772796951)) (node (lf 123159866687640) (lf 139653010145376) (lf 123159866687640) (lf 123159866687640)) (node (lf 141304358953151) (lf 828737101985349640) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 101715094462613) (lf 711652308303462424) (lf 101715094462613) (lf 101715094462613)) (node (lf 499741) (lf 8264952087519248678956) (lf 499741) (lf 499741)) (node (lf 876645) (lf 10403037198) (lf 876645) (lf 876645)) (node (lf 3440927) (lf 747675606690611214) (lf 3440927) (lf 3440927)))) (node (node (node (lf 79791760605864921497911300) (lf 3211625) (lf 127555697705016) (lf 79791760605864921497911300)) (node (lf 57727112241161) (lf 8855148809891132719132) (lf 57727112241161) (lf 57727112241161)) (node (lf 5167996997) (lf 954862082686631988) (lf 5167996997) (lf 5167996997)) (node (lf 7584194637) (lf 1130534359494672422) (lf 7584194637) (lf 7584194637))) (node (node (lf 96217938911371) (lf 131954482479176) (lf 1071965570347876400) (lf 96217938911371)) (node (lf 1071952929991475342) (lf 8855446047466539712540) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8117540287063797563540) (lf 139646433067072) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986896947) (lf 1130537661385048152) (lf 7986896947) (lf 7986896947))) (node (node (lf 117108525670533) (lf 783705505100316688) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772813337) (lf 774711499716657192) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056403) (lf 882790748243132424) (lf 2056403) (lf 2056403)) (node (lf 70926084087873) (lf 9076680864566774104072) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 253979) (lf 774702703892070424) (lf 253979) (lf 253979)) (node (lf 12819226783) (lf 1008900880973955116) (lf 12819226783) (lf 12819226783)) (node (lf 1089999768121016514) (lf 1130494775867523092) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3178801) (lf 107762072190996) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 90119) (lf 3326259) (lf 134150351650836) (lf 90119)) (node (lf 1286173) (lf 94568200896536) (lf 1286173) (lf 1286173)) (node (lf 11806208975238779568176) (lf 11543314476) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693637) (lf 891797948303196180) (lf 7315693637) (lf 7315693637))) (node (node (lf 92918464454791) (lf 3195245) (lf 140749837434936) (lf 92918464454791)) (node (lf 10920724719606218145800) (lf 756690502929416220) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 7315496973) (lf 98961147297844) (lf 7315496973) (lf 7315496973)) (node (lf 110016382146554406048989228) (lf 138001057775664) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11745222791) (lf 622659) (lf 1153051255569743920) (lf 11745222791)) (node (lf 35737416622125) (lf 6346436652957855711262) (lf 35737416622125) (lf 35737416622125)) (node (lf 1761367) (lf 1008923970718318656) (lf 1761367) (lf 1761367)) (node (lf 16309182643) (lf 1130534363923857512) (lf 16309182643) (lf 16309182643))) (node (node (lf 7822230220957885309074) (lf 7822230214356251344912) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737953542169) (lf 783718698971414568) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810525) (lf 1130522262853320712) (lf 1810525) (lf 1810525)) (node (lf 17248944352) (lf 9076689871766028861448) (lf 17248944352) (lf 17248944352)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 135249997512726) (lf 4630585349)) (node (lf 855771350710796430) (lf 83567179120664) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926681115943860034904130) (lf 131952938975276) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047274535) (lf 1130512368188047382) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 3375485) (lf 127557845188696) (lf 13624254603)) (node (lf 7181017131) (lf 783712100693688348) (lf 7181017131) (lf 7181017131)) (node (lf 5167980561) (lf 117659824472116) (lf 5167980561) (lf 5167980561)) (node (lf 13503584177088541540398) (lf 140747891277872) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 79724123619464) (lf 6641512492847125954576) (lf 9003056044246666379320) (lf 79724123619464)) (node (lf 62125695639569) (lf 783713200876404766) (lf 62125695639569) (lf 62125695639569)) (node (lf 135804116164807) (lf 15033172040) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975031351) (lf 6124958618387998687240) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 87421443301511) (lf 9664266256) (lf 87421443301511) (lf 87421443301511)) (node (lf 11584834534455200006170) (lf 1080956277062369320) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 8523620447) (lf 698140415009931276) (lf 8523620447) (lf 8523620447)) (node (lf 3293449) (lf 129751768203276) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1543577607) (lf 3391829) (lf 8560181045397803286550) (lf 1543577607)) (node (lf 125355869667460) (lf 954846689523990552) (lf 125355869667460) (lf 125355869667460)) (node (lf 12027736550504384708614) (lf 963865983540789294) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 13154607172) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293049483) (lf 1080947480969109528) (lf 140753863966836) (lf 95118293049483)) (node (lf 11068532865973856059404) (lf 85767007682588) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14295916691) (lf 589878) (lf 14295916691) (lf 14295916691)) (node (lf 17114718383) (lf 1130531062973005892) (lf 17114718383) (lf 17114718383))) (node (node (lf 15944596496403) (lf 6198817656675055681552) (lf 9445840960107865620550) (lf 15944596496403)) (node (lf 93091568025198314593337364) (lf 10603642910) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287332377) (lf 9371909876321398472788) (lf 53332287332377) (lf 53332287332377)) (node (lf 1711438234930479196) (lf 107761266884616) (lf 1711438234930479196) (lf 1711438234930479196))) (node (node (lf 48929945346057) (lf 702645109585575960) (lf 48929945346057) (lf 48929945346057)) (node (lf 9224227824150015983770) (lf 8855446054063609479208) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338137) (lf 1044920335097200652) (lf 6510338137) (lf 6510338137)) (node (lf 3408153) (lf 6124994650483552600078) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355835527) (lf 3440993) (lf 13288128560) (lf 13355835527)) (node (lf 95668787273862) (lf 9371909843336049639448) (lf 95668787273862) (lf 95668787273862)) (node (lf 4899512329) (lf 7896161322331974303790) (lf 4899512329) (lf 4899512329)) (node (lf 128108541542568) (lf 1130504672680280102) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9961376916589078724614) (lf 12080021539) (lf 882806686598234160) (lf 9961376916589078724614)) (node (lf 91276186993368266130636814) (lf 963856087936237596) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 134704738771155) (lf 1144046255204073526) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507192107241) (lf 1062958374113345606) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117108257235091) (lf 6420241635954756255760) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424633258007) (lf 116558836432926) (lf 65424633258007) (lf 65424633258007)) (node (lf 12765570287955020955674) (lf 698139315229851656) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 9408965512754617893054) (lf 1071931485487235080) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 101715094446217) (lf 86871619387416) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564735) (lf 94562832269356) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 1130511268139532302) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211559) (lf 1044913185855242254) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 7305739396888977145876) (lf 1106053)) (node (lf 85837127663780156267462668) (lf 7895990173451506008088) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11806492703664705568816) (lf 1080958476085723180) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15638241477) (lf 1130531059751780372) (lf 15638241477) (lf 15638241477))) (node (node (lf 92919001325701) (lf 3285391) (lf 129755526299716) (lf 92919001325701)) (node (lf 15637749927) (lf 92369446043676) (lf 15637749927) (lf 15637749927)) (node (lf 13624729743) (lf 98961147363380) (lf 13624729743) (lf 13624729743)) (node (lf 1080994218402152620) (lf 138001997414448) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9346855575561) (lf 14362001475) (lf 7305793459875714990136) (lf 9346855575561)) (node (lf 26941189333009) (lf 92369580261406) (lf 26941189333009) (lf 26941189333009)) (node (lf 65426915254295) (lf 1080987063388209216) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852564565) (lf 1071986464089030764) (lf 7852564565) (lf 7852564565))) (node (node (lf 1237015) (lf 79169937915920) (lf 1237015) (lf 1237015)) (node (lf 101716973658265) (lf 810740296198815784) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510321693) (lf 1130533257969762312) (lf 6510321693) (lf 6510321693)) (node (lf 3219847) (lf 9445705818034183798792) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9463472261) (lf 3227973) (lf 828744798566744086) (lf 9463472261)) (node (lf 8191210140077751713934) (lf 1008889885857595416) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115943859833552900) (lf 98967723868206) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798663) (lf 1130533258909286422) (lf 7986798663) (lf 7986798663))) (node (node (lf 1155085) (lf 3473789) (lf 135254426697816) (lf 1155085)) (node (lf 11745452171) (lf 8855220867485170778140) (lf 11745452171) (lf 11745452171)) (node (lf 7584096329) (lf 131953475846196) (lf 7584096329) (lf 7584096329)) (node (lf 140203907735783) (lf 1130522266074546232) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9731932296) (lf 7822104113566684741648) (lf 9002902928456405270596) (lf 9731932296)) (node (lf 3557187603) (lf 8264925058224903012382) (lf 3557187603) (lf 3557187603)) (node (lf 9076798002144061571222) (lf 1144030862041055308) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310323415) (lf 6789068426640514777096) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118208171532423) (lf 9664299024) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548443) (lf 954855485617012776) (lf 1548443) (lf 1548443)) (node (lf 8523603999) (lf 747682759690207244) (lf 8523603999) (lf 8523603999)) (node (lf 3244301) (lf 140746884644876) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617368583) (lf 3359063) (lf 9445831926520331796502) (lf 2617368583)) (node (lf 30239724216359) (lf 963853888912982040) (lf 30239724216359) (lf 30239724216359)) (node (lf 4899528773) (lf 1144009971319963694) (lf 4899528773) (lf 4899528773)) (node (lf 62129453998121) (lf 14496784472) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 95118293049477) (lf 810733698323603484) (lf 1153012772662280230) (lf 95118293049477)) (node (lf 130303739125901) (lf 85767007764508) (lf 130303739125901) (lf 130303739125901)) (node (lf 8929188018558074372242) (lf 139646433067062) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856946225) (lf 1130534361507938372) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 29139004497941) (lf 711647910256951312) (lf 9445795942803289505896) (lf 29139004497941)) (node (lf 12416622741) (lf 963857187447767070) (lf 12416622741) (lf 12416622741)) (node (lf 123709622509781) (lf 139652204838996) (lf 123709622509781) (lf 123709622509781)) (node (lf 1711431637323710524) (lf 129751499767816) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 48932092846101) (lf 85772107743256) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362575901) (lf 139649252048936) (lf 4362575901) (lf 4362575901)) (node (lf 1153045214564942040) (lf 1130534357749841932) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391773) (lf 9529851918) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3162467) (lf 15972810800) (lf 1122313)) (node (lf 126455515504774) (lf 131951596797976) (lf 126455515504774) (lf 126455515504774)) (node (lf 7047159881) (lf 9371909855430677545006) (lf 7047159881) (lf 7047159881)) (node (lf 16040960235) (lf 1130512369261789222) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956875) (lf 548918) (lf 1107986671322202160) (lf 9731956875)) (node (lf 131403384971407) (lf 7896161312436369653788) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510599237781) (lf 123151745351744) (lf 121510599237781) (lf 121510599237781)) (node (lf 1153054011731837160) (lf 1130537660177088582) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 86321931657349) (lf 7822194185559232315408) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407855638) (lf 123155906297886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056413) (lf 16845438984) (lf 2056413) (lf 2056413)) (node (lf 8658083905) (lf 7969822176946659196936) (lf 8658083905) (lf 8658083905))) (node (node (lf 828746454143238280) (lf 8855193843688383250456) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8523358271) (lf 1008900880973873196) (lf 8523358271) (lf 8523358271)) (node (lf 1876163) (lf 1130533258372415502) (lf 1876163) (lf 1876163)) (node (lf 3457321) (lf 7969885230639977381902) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 9445624759837960749076) (lf 1138823)) (node (lf 990895282651873420) (lf 9371729699350954491928) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 614467) (lf 116559775957036) (lf 614467) (lf 614467)) (node (lf 1941733) (lf 10403102742) (lf 1941733) (lf 1941733))) (node (node (lf 756683911430455428) (lf 3195253) (lf 140750642741316) (lf 756683911430455428)) (node (lf 12416524425) (lf 774704901438930972) (lf 12416524425) (lf 12416524425)) (node (lf 130856783528134) (lf 954862082686812212) (lf 130856783528134) (lf 130856783528134)) (node (lf 131957302001836) (lf 129752774836272) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 1140973577) (lf 16107044931) (lf 9002893914660080746552) (lf 1140973577)) (node (lf 62125695688721) (lf 774706001621647390) (lf 62125695688721) (lf 62125695688721)) (node (lf 103367511432038939215151126) (lf 17046683712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134705544077493) (lf 1130538762373087342) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 30238650327059) (lf 79169669562384) (lf 30238650327059) (lf 30238650327059)) (node (lf 12416516248) (lf 98967321215016) (lf 12416516248) (lf 12416516248)) (node (lf 761933) (lf 1130537656016338952) (lf 761933) (lf 761933)) (node (lf 3416479) (lf 78074720927756) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000375941) (lf 3211591) (lf 7305739397988488773654) (lf 10000375941)) (node (lf 12148121769) (lf 83567716073496) (lf 12148121769) (lf 12148121769)) (node (lf 125357547602052) (lf 954858784151748654) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577798375) (lf 1130538756467507222) (lf 16577798375) (lf 16577798375))) (node (node (lf 42333143965709) (lf 3383707) (lf 135255500439656) (lf 42333143965709)) (node (lf 1417261) (lf 810733699665920028) (lf 1417261) (lf 1417261)) (node (lf 1513271053890715720) (lf 116553870213174) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 140203907735727) (lf 1130534360702631992) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10134659219) (lf 9371630615761105649680) (lf 8707908145663846449220) (lf 10134659219)) (node (lf 16308936883) (lf 8855247890182446678046) (lf 16308936883) (lf 16308936883)) (node (lf 1777753) (lf 1080987063388209228) (lf 1777753) (lf 1777753)) (node (lf 135805928259798) (lf 82472499068936) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 963853893275631750) (lf 123154966773776) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1564827) (lf 954855485617045544) (lf 1564827) (lf 1564827)) (node (lf 15101321375) (lf 828747552983023628) (lf 15101321375) (lf 15101321375)) (node (lf 3326223) (lf 7231952416195958210572) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4765048839) (lf 3178841) (lf 108862791794726) (lf 4765048839)) (node (lf 88858040197222780681601030) (lf 1143997876692156440) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973286983) (lf 1080959575597318190) (lf 5973286983) (lf 5973286983)) (node (lf 13282128667113555558440) (lf 15838961772) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 774704907479523466) (lf 878297596391964716) (lf 9002839861568947552294) (lf 774704907479523466)) (node (lf 1433647) (lf 1080949679992602652) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 1008923970718318646) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584194665) (lf 1107993268392067099) (lf 7584194665) (lf 7584194665))) (node (node (lf 46731190509573) (lf 6346436645261274316816) (lf 46731190509573) (lf 46731190509573)) (node (lf 16443154581) (lf 86866519457822) (lf 16443154581) (lf 16443154581)) (node (lf 123159866687700) (lf 139652339056726) (lf 123159866687700) (lf 123159866687700)) (node (lf 14093889002893308837950) (lf 7231871349203642138632) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 10330573028832560988168) (lf 6420178589958019465240) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 499765) (lf 95669054717996) (lf 499765) (lf 499765)) (node (lf 140752589668568) (lf 1130538755796418572) (lf 140752589668568) (lf 140752589668568)) (node (lf 3522845) (lf 130851414065166) (lf 3522845) (lf 3522845)))) (node (node (node (lf 40134926082057) (lf 3309923) (lf 107764488110136) (lf 40134926082057)) (node (lf 57727649128487) (lf 6641539521041959993372) (lf 57727649128487) (lf 57727649128487)) (node (lf 1925323) (lf 131953073193006) (lf 1925323) (lf 1925323)) (node (lf 1941613) (lf 1062940781927301158) (lf 1941613) (lf 1941613))) (node (node (lf 96217938927759) (lf 5100863523) (lf 1044942872669356080) (lf 96217938927759)) (node (lf 131404458745999) (lf 8855401011470265925660) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510330671253) (lf 123151745384512) (lf 121510330671253) (lf 121510330671253)) (node (lf 140753663525096) (lf 1130531064315183192) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 117108257235077) (lf 783705503623921680) (lf 117108257235077) (lf 117108257235077)) (node (lf 1515577) (lf 6420241649148895789096) (lf 1515577) (lf 1515577)) (node (lf 2056415) (lf 137997836484616) (lf 2056415) (lf 2056415)) (node (lf 8657969249) (lf 7969876220142187741192) (lf 8657969249) (lf 8657969249))) (node (node (lf 972878684850667656) (lf 774702702415675416) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4228243487) (lf 94563100786732) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 1130538755930636302) (lf 1990891) (lf 1990891)) (node (lf 3359023) (lf 82473304375316) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 873778601320824964) (lf 3408193) (lf 108861718052886) (lf 873778601320824964)) (node (lf 10551960965571011592206) (lf 8264952076524132401176) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1663171) (lf 9371909854331165917228) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 137998776008726) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 3342711) (lf 130855172161606) (lf 1138699)) (node (lf 1044936279962468488) (lf 7895981168451274506268) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130856783495310) (lf 1144013269854945332) (lf 130856783495310) (lf 130856783495310)) (node (lf 69826438291503) (lf 134150821412912) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3288473613) (lf 5829855753602429288464) (lf 9445624779629170049080) (lf 3288473613)) (node (lf 62126769446957) (lf 8855211861385427648542) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610110881943) (lf 139646433067080) (lf 122610110881943) (lf 122610110881943)) (node (lf 1103514964915290292) (lf 7969624018563054534664) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 84023517546404981246148614) (lf 9664200720) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 499755) (lf 11274731560) (lf 499755) (lf 499755)) (node (lf 15101304989) (lf 698136016963354636) (lf 15101304989) (lf 15101304989)) (node (lf 3358983) (lf 107761535320076) (lf 3358983) (lf 3358983)))) (node (node (node (lf 13221666949) (lf 3457357) (lf 7305793441184017317910) (lf 13221666949)) (node (lf 15369412777) (lf 1008889885857677336) (lf 15369412777) (lf 15369412777)) (node (lf 12027736550504451858498) (lf 11677384750) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040911047) (lf 2056240) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217805837) (lf 3539327) (lf 140753327095916) (lf 42334217805837)) (node (lf 11068316686594672508940) (lf 98966515908636) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 5839167571) (lf 524342) (lf 5839167571) (lf 5839167571)) (node (lf 16040943791) (lf 1130512371275055172) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161207443) (lf 702640711539064848) (lf 9445840959008353992772) (lf 14161207443)) (node (lf 64325255864371) (lf 86866519310366) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332287348809) (lf 17046683724) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056435) (lf 7305586267904576503816) (lf 2056435) (lf 2056435))) (node (node (lf 13745439023113) (lf 6346382606463792283672) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056371) (lf 1144006672785178664) (lf 2056371) (lf 2056371)) (node (lf 2089183) (lf 891797947766325260) (lf 2089183) (lf 2089183)) (node (lf 3277077) (lf 8560172032700990390284) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208302727) (lf 3539291) (lf 135251071254566) (lf 11208302727)) (node (lf 88859811120685952352403462) (lf 9371900836136794882072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 1008901980485681198) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789388457) (lf 16510050422) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 25840603766799) (lf 11543085091) (lf 8707908129171172032550) (lf 25840603766799)) (node (lf 61026184060967) (lf 963856087936204828) (lf 61026184060967) (lf 61026184060967)) (node (lf 102762089264516544363790356) (lf 1080987063388209206) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8657969257) (lf 972886381565771846) (lf 8657969257) (lf 8657969257))) (node (node (lf 83418980840614172431630340) (lf 756683907067609104) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772698647) (lf 1080950779504328734) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159866671256) (lf 139654083887216) (lf 123159866671256) (lf 123159866671256)) (node (lf 9445881521099734106334) (lf 882780298319101960) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 119307280507029) (lf 711652309108768792) (lf 119307280507029) (lf 119307280507029)) (node (lf 12685058221) (lf 8855247897879028072492) (lf 12685058221) (lf 12685058221)) (node (lf 876647) (lf 747682759824424974) (lf 876647) (lf 876647)) (node (lf 3473695) (lf 6789149494732342476814) (lf 3473695) (lf 3473695)))) (node (node (node (lf 79791760605869319544422404) (lf 3228009) (lf 129754720993336) (lf 79791760605869319544422404)) (node (lf 31339370061833) (lf 86871887822876) (lf 31339370061833) (lf 31339370061833)) (node (lf 42336231399437) (lf 963869282075590708) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194605) (lf 1098969578946330662) (lf 7584194605) (lf 7584194605))) (node (node (lf 10671480971) (lf 589891) (lf 1062977062656868400) (lf 10671480971)) (node (lf 1071961176664260750) (lf 123155772080156) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9003002018649834406036) (lf 963886874261880896) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896691) (lf 1130538760896692312) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136348821) (lf 7822203192758487072784) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953558569) (lf 8264916056523206393896) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728667) (lf 1130511267736879112) (lf 1728667) (lf 1728667)) (node (lf 141304358904033) (lf 9445615746041636225032) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1286299) (lf 7822194189957278826520) (lf 1286299) (lf 1286299)) (node (lf 17114325167) (lf 1080958476085624876) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 85222083657748) (lf 7315726437) (lf 7315726437)) (node (lf 3244337) (lf 108861583835156) (lf 3244337) (lf 3244337)))))))
set_option maxRecDepth 524288 in
private def p33819 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4aee16e825a8c5f1054317850b08894a4e20085c3045520461af834310224a4a95cd1c7106d48a691487ec8a3f21843f5451b8a3e146c2c252b78cae488443d52b585be096a959c5f70e314ac6209860909aa10b2914c81b107a110a299c41d245114c629885730a654abe2a884c30a5d4ab637f86190bf94aae26b842c89e31864278922aa303106c8c052a986d24a4a953c62f0a2211123d3c8610f4d4a960f1805d01314a8e321806108994a86017812324cd4a7e3068666a53b1c6419b8692a52708c4949529b836e06d400980f901291ed644e87b4a53317ec2f992978a46113294ac013001e06c2949c62700a60972948c88f0f854a3e2ce85b10ba1471603691c4a51b05cc2d084fea51716cc2ea52898b7e1ad43af51cd87fe4732943c3d107b62f625e5c77b0ede2f2a0dcc1b91ff6073483d41b98396074480041b5837200640da5285870a1c82122c03904894a0e1f685a9240d3fde1c4837b070a289a390ca230716323238ec71d200241ec0e090208e3b1c747fd81c91fed1c760e781c320351a5e3888af28d271c842f6871c8bd71a5c2f58692a503165c05c92090d0a0b1493fc8af0feb224c3fa527d893e125c055810aa4f7189432b44eb89d61612068c0a301a149e637f871aa4ef1bfc30c871a845b0ebc1d485b7045949d607f801ea4e70ff413749d993ba27641bc89daa4e304dc0d9526f8aee1262441c81b11051e2e3c5887aa4db04dc0c4526b82fe0d62934c0a30215499e05180d48e731cf43c147358e6a17cc39c525d82d64972932c64504dd17662b485d8a4c716cc2e885d98ada125a2ebc5d90ad2175a930c36f1176203e450880ea4bf18f43ad8732a4bb1684207525b8d6a1e0a8e7c3fd239d085e0ff8216a4b316dc2e852578146034a92ac20503fe034a262c4c50e11225e4528896a4a70aac00f5231809648c2928c36104b9493e07a812ca49b1e843c5c78b106a110a925c633088710542215249882a015c2224899911e2262923c03f0309491632085fca4870974920d17f0f4148fe09f851b099d48f62d98498a47722943d147ff90fe22743ff52398caa48de12d9235a2fe21ea919c8a30ff93eae08f8faaa4631054221807d106a228c3d0522f88e611646c1522d915a21264508848a457106c914c0350871489e2fe873f0e061612331c6350cc522a61f584088f2f22a43cb88650b9148961e7840aa44716343a3442b882610aa21fc415087d48864518834a43f017404a521d80b6018424c521b87ae1d2290cc6350cc1485e209860308ca10aa90ac5b30ba1484e30184690cad20461c687e511462042908c2a90152042a907c11f02323e5a06dc5c308021d9206bc0d70022036a903d2070b9148360fe83f303220882905c3eb23e148261ed86850e99481e206920590d221ac412422b840208aa28bc5170f321f726adcd5b1a261dac6874d5b8ef21dbc6ad418d83f6172426c820a830f061c009818c813b00cc30d8351052e092204dc09d001e026a3c7c03f08691e36006878f0f19480e3ac9201916a218a3e4c8a10f9147fe1ff8766a3fb183c21951fb852609b28fcc6d30c4219628fbc521089947d631d826c85db02a4176810aa3e700fc0c451f187a210328f7d16115d602e455251ed826e06da3b3c73d0ecd47ae20d8041003d47a630a84328f7722943dd4889914622228f3c61d008210da42ac137007a0d5c0c440ad840a02b23ecc8550fb1479611c801ea3af475c3ec51e38d320bfa005c6230015478639e826f0c8219143b351df8c8a09b28eec137036145962cf9164a3b7042417f51d987c608528ebc8b710c547560be816b003d05de0b38177003d474e08491d185520bfa10ac5a10429473e2e08201021208b28e6c73d0b7e1b1c3b251cb8c8e09ba3d7c89d0f5d20c641887bf911e1efa8e4c6ff0e31471e452882ca38b191c136484f916e213a8e1c7cf10c91fce45587f2a38345d44324855916e229a429c86b10a91e663cc8852a37f202c45087d0a37b06a40fb47618e7a1d82005c00b0002180c2158657237720b4452887ca3730fbc1fc8c42a36f202c45088aca36b0aa417d51b38c6e19828d8c60d0e3617cc330466b8bd21cca334c6690bd219aa8d7c79b116146b60578677234946ae31e8732a35301c47a1519787b2465a8d3c8b5114d0c0e1dd8302a34b0aa416a518787d2461a8d1d1910815468640f87cf91561f3a8cfd1910811467620f84210b09466e25f8516a333051438584fea32f166c33f874ca32b0aa41ef83c6a32707ec2cd820aa32345d440f518f87c246360b8840ea317085c10983e1031146261279050a30f0cb41b751858b361d2a8c1c17903f1460630c8438a2ff228c3f24827917e10243cec79d104d21be3c5886f0bcd1fe644987f8a2fb0ffc3c047f7916e1fda8bdc137003d45e6100822ca2ef130c27f5175915622a28b9c1fd06520fb4206822322e320748b7c8b70fb145b645e87e190d61f8245ac8b7116945ae05782d4a2d310348b3c8b5116e20728b2c3e3042d458e1f583cf03f60c1c20680b5104a08343cdc79b0fa945868b08c11016e25ca8b0c0b5017e26ba10ac1ff02e60852208c5f70be2080411581a90e6d103e0ff8214873710441cd840ea2bf07ec2c783cf041545760fe85a907da08828adc38107d2103a8acc675078216128abc477092d) (ReplayFast.packedGroup 6 0x196e32d84b8a6f3135c21452eda64e4bb29bbc7cf22bd4dd62ff86d70ca14b8e02992e2a46b4cdc3719234a6e721ec9b8d22124954dbe3818736a56f18942218603256d4db62e19178a6d700bc095536982da050a96ac02b25a94d9e304842ca6cb0b7412d47918f2203a29b1c5750ba94d8601a8436a6bf18dc333535d893a4d6e05380d2a6b30cd40a153578dd61982975c63725d54d5626d8d188f231ed43c853538aea174232dc845105d196632d85db0cb146062db822889f313e48c053518bd210da9a7cd250336331a9a6c061116d4d2e01a933ca693170c11753478b8208a2973d2e708554d1630586e70cc94d0e02e81b6a683004c0db533fa3764bfa91ad23525fd4cf63078436a67711e424e5337809e0b74313825aa5ff180c32a52e18c7e113296ac485242d1fb63f6924aa577185421b52ad8186007a955d24b0c660b743f652a78b6e45e294dc59f04251fb641e87ed04b54a0690a85b32661490e320826aa47317142ae52378ab615748c5c59d2515461e2e0840122f11efe3df800ca2b3191c22648b78c7211320c6c58f031922ae3228732914b01a499b48a380c64a6a450c279248522760ff918a9127189c91c488f8bfe4bfa43cc627246d21de1ed9280801711a400548758e824562439c049257521ae20d92ac90d3015c96a4861882a4a9a42fc05725c1082e0fd820a843b07f410e422383fa088a106c1fb0419083e0fd820e841307ec10444278826109a214c413085110be209842e90bb0de48c3422183fa088210fc1fd043d097e118825e84af08c412b4445882a111212dc23104b509661188258888f1054223482988d24aaa3f1c8290fc51f5e41487d6900f21ac403484b90d621a240dc86b10951f2e43587ca8f3f206c3cf47b790361eda3d4c81b0f511e5643087949077218441d483f912620fa3f7c8930fdd202e450880a900b22ac40248039156200a40bc8b7102d016645b8058901b22dc4064793911e1e4a422c89d10890cce45283328f5b22943d64801914620023c4c8a30f11179e43c85e690b721dc2f3485990ea179a40cc8730bcd159e42f8566902f21642b3480790ba159a402c85b0acd0e9e40c83a69007205c1d3433390060cca400c80106651e7e40383328f27201419940598f3e0162006c79300191e463c8800c8f131e2400647958f2a003299cc5f70d1d48ce0ff9232a5a3014496852bd8b3e4962947c54f251d4a660359298a547015c95e523f883a4a8a262c73f09891086210923ea5131cf4944524b80ae492a3c7c41b0f1d47a620d91e8a3fb106c8fe42ed80ca0bb28b2c1ff22c9050e10181428e131cfc384475f8e7a1d7a3b1c73d0ec51d9639e8764842307fc108421383fe084a10cc1ff043110d620d84348ceb1d0433a444d883a1132267c421099d08a61008228845f080411742278402089a8c2c3dd230910de20d84368867106c21953018b7e4c0252ec64314b947ee03491fa81b71cf406d51cb80da472a8f3c41b23cd4cde0da80f704cd4cd60d1801ea66703ac00f481188d220421a5c34b078d4cc62b6849ca65f00d420e8619086d4cb635c86f0a65705140f945dd8d46177432952ab805a4aaa91cc27724714ca620e852125454c9e2b4856d09314c9630a92d28fab1f541d3886b10314c8e02f864104d91fb640d87eca5ff0a0497f52e384f64b8a91bc277046247e416f9236a47308c416f86d324714c8691a8654a4531894914489f8c4a1e2a408c02d242646ec95547c584f62042395c72b113e1f1298fc57b0a694c763228268908f22ac42352ab8826180c955531ba342101a987c415261d13de09d858489d713dc275442d882610b298cc6010cad0976118825ca5c708c431392e2a49b1894926410f821e01f298bc06924c94c563128442a62700940e6807ea623040400f530f8a1a111295ac23125694c360538584a617180c31086d30ca94c2608d807ca59b1bfc30c92cca60f46ec93d53058cde1a32441c7a911061952981c8830f514c0636391fea5ff1b6432a52fd8262070c0cf52f383ce4bca97dd24100f14a5e0359296a5f313a42c244938926161252ec41d00d614a422648878a8a297224fc8a5110d126e24d8575093d1ec645187b0911b227444652f78fca0caa97ac1e925e700c404c52f18d464bbe3f6881b112120563078814a57f1dfc2da85d4902b13cc95f47c3916e20541d347a58f86223c3d252bb846209d495d52ed8b66173a975c6ff0e614ba61a184db02bd4b9e2ed84428883105422052e186be4af242bc1e9106b00c404a454d906a228c42b854c8a0b076c04c45018a0215ac28252cb80ae4b8221cc41b087148ce2d08212905b20b4452805725951f9691987e4a5cb18cc02b9228a5c70d7c12e52d388364b4a970c62f0a3e020e1188082a5bf19b434352dd86a6061a96dc7050e654b662838734a5af04c40cf52978c72107494b52d5882a0da495392bd0a3f147c41d52d3807610da8fbc41d0c6e47da968c62b0885227e40d889e90e3229443885e69137228c44d52cf8c72183c33352cd89f20d4c38f52cb906e492a928c2310092020e3189250810302040008082a59307748f652bf88364afa963c63324614b163e787daa5871254096523ba47620b2960c02725614afe01f8438a57b08c4319825ca3f718ec8fd5243846207141af92430101)) (q (ReplayFast.packedGroup 6 0xaf4a75c48711b553a624a8dbf040608148f5801f1b765364a73c44f11f1539612394e38bde007aa70c3ed0815236e101820511b6007aa6fc203040a007c1d783c105aa53746e58e77083a3b9c319841b1d9200ac2f7824704e2537c780829b1b1a046c22a9230a9bf09c473b841d1dce015c319841b1d92114c30194df1076110aa6fc63311024f02a6ec203040a007c20d841d0bde535c6e58ec91dce00ac1238271051a0a3c6c68f01023611b4a6dc6252461536624384831b75535e2f7841d0836535c15e848711b5535e10181ff1b7636fc303824704e20a2c146828f1b6e35846e3802708da012c36c86250caa21f444091c70f4e10b403f84d1037a072c0c28da2a9ab37346e585ff1b66080c1028daf23d6007c6dd841d1b7e015c229889291af080c10288d7003d1536285854d0c5d534e05f820ca9a305e41c781f4a99f15144d354cd8c2a184c27d54cb8ef616348d1874ca993163ca0754c7835a06bc00f54c5855e0bfaa61c5a50b4e3432a60c5f30bd21c7aa5fc58f296952f62de81a9045152ee2de81a9045552e62c794b523861722a5bc57b0aea14ba8ebc2230593475c2e442c385920e7c161549b8aa2526a98fc5b9263e1282a5ac3d9016a08327b6c44f08ce3db2a59c0f50896126aa58c6950de152be05780dd025552b6043812ca95715a42b69462a9470f3418394a28acb0244097447d80ce14d2180c56508fa137a17ec301076a0bf2a54c173246551e61f09478a94f03ec35c82fea94b019c22654a385460b12a50c77f293f1adca4a549d992a0de4663510b8d26442aa4dc17309f952663b4928aa92f1e742b3549587fe1d92a49c59f231d52468b38756a91f051494d548d81ba4a02a45c2a3061221daa44c711068d521e2658142a90b00c404b548380ca099aa40d1c50935517ea2f88aca8ff0fec2d78758a8fb16d42e9547b88f202b2a3cc171042150860a29420a8ef0f64a0387110fae22cca3354758b2e1d32a39c59f242951c603491dc82731c1409c51e381ba478aa37c7c30fe20b02a36c39d06d551ae2cf928aa8031674a0054698a6e175aa33c6850b2e1d3a904c59724110d161d28344a8cb1c448db54638d7203ec24e546181220e3c0fc545f90921382a25c479289551763ca885aa8b71a2c34485fca8b30fbc3ab545787ae1c443a5542b87c60334108816302de021404892532855515635a86f2a89b032ca265453855203ec36383ff05fd51463b485d6a89f1a6c3ac544d818a007aa25c0ef015951262eb85d10b6a1e02a23c615087151162049443a3221d32a1fc59f287d51063bf85d6a87f45942078037018e058c00f436d849a0db28dbc3d7236e1d2aa1ec80f0fb950ee30c843684d309a48e586c1093550e63208268a86f167c20754358d6e0ffc17d943380ca0bfaa16c3e3285950c645a8758a85f131c0a1484d8fae2132a16c59f27f950ae066821105aa05bc30b8248a8530f742cd86770e99509e0b88358a84b130c2965423889217f2a10c70b06b1507e127836ca83b0334108541b8aa64852a0cc59d282f155490a541585b20db2a02c3fd2809504e1fd875722da088aa08c7271aa5503e0a7820aa36f46dc1a3540d82fe103a273c4e70b09502e3938756a8130cb43e154018b625002a03c3d30b2202fc0ac820ea80b03dc95354038aaa16742e954018a9e174a9ffc0330131214e42988bca7fb033410b53fb8f9e1f1a9fcc4f50d2540b62cf82169e7340b49fc805700aa3ce29fcd02d1eb2014c79f502d808e0124025902ca7ef18449fac033048d4fce022811500f145ee031917aa7e3048404053ef826e47aa9f6c63304b504e609c833aa7d716f411553e9823a02029b3c4db26cd0bd603282f4a7cf189c32b52138c4e484a9cdc02508d64e6a9f2c039048d4f4601e93d0a7c701a413653e1807a186c1ab8248a7bf1b8c32c53dd807610d29edc61d08654f6603e93a38f4e4e8a9ebc6730569043e0118045021d4f5614591c49107220c03e451d8a3a14642c253d389e61e3a27cc03f09f147d614791f48927123c24952b58c5a4ad29e8c2990c221a9e1a782488d4b1a942ef86a6a79f18ac011811d24614f363168049022e0b9403e924104b54f2e31d93c98c22199a9e3c06923e94f16323826aa787017c04c53c18dc6116432a53bf8f121eae3d580c0a43f078c90f53bd80660a6c95253bb8a0e111a9dcc05306be09729dbc61b04911ffe19587ff0cb14ed62b4852ea7670f7c8d253b18c224ebe31c8666a75b06940a153ab80ba078404c53a985364e9e02f91f4a74b184412353a3910219629d0c5730ba14e7e0488bb4a73b015c31992b4a737135c2165399a6e619529abc63526ad4e5e30e8248a72b0ed416a53938c3a091a9c8d30f0a1a15329c7c05d03c2024a9c6c061012d48d63139234a67f4cfc8e553798c4e09f412d47ed8c66015c16f87eca66700b49bc5307936a26dc29c89b2a4e3180c98392d4a48704dc999927085eb0bd4921533f821206d297cd33f25a913be27792f8a61f0154987538b8056121497353898b92201443252e78972210c42091c724424b9a9c3c2b10bf94e162b9857b09394b462bc858309314ae695c92d0a70710ec24d53818be21a32052c0a50569196e96a84850cb54dfe53785411aa54df627d8188a6f7167490a53458c6a4d1290bc483242d) (q (ReplayFast.packedGroup 6 0x12c149835323d63b1456d88f711f202c400f803d1c1a10a43d1807b037a06fc6b84429a38e1e340a5842886a7371c6c48ee302420a4c025845b0046080c0ff820523d63b1456d8c0311f2007c01e82411c1a323c0a7815900f648ec2144293840608142428dfa83bb008472981dd119a0a4c14793448527077414988cd0c1607743238d9903ba0d4c675857911ca38f41db87650ea636446be8d791b3a118c24284051b0a33f48fb871e8ea70edc2bc87650b06127432381211aea35848fb826f01f6119c7548edd1db210143a989a09ac311c42338ec091cb23946b04ceb86a638f44668e0b1ac236446be8d790daa121468d86ed1b3a10146754e0b8af2160c24e81dd1c7a04841478e0b04fe3902705d3c51c0f03ec4af429385264712701d35f0a5d366637686608e3f1d4c6cc466580fa490495a41dd883a1c7c31c8583078215e41db82050402199417d81dd09391a4602492fb25691996466860b0406081433786e70d224794332471f804238f410182051b8e36247398dfb1c063c1402482750236008c242846700fa1e8c3d091c722fe10ac2ed88730e3d380e02482750236008c1018205256a1fac3d3807d08ce37ee8f58ec49b7704944ac4183840607fc01e834f03d6060a6c0c27f1d6135c694a8e2a94a7008c0138dba8a9b135c2a64981930225c44b4830b133925c6183831512e126064b38981063e25e246dc62b246120ce2f886608e3f12546f540218042080c10291eb08e611946be41dd825e042a010ce3d1ada077446681210e3e370c37180208e3f38f46b6871f0dc620ca38fc8cd0c2e236c9828205040647ac71e88db03ba1b8c38f8ec1090a346a38fce3d1ada048437182050406107400f803d23d6236c14188cd03fe196c7018ecd1bf6188432a86011da635c43d191c71b02294c38f812f12c51c7e30b823d04721a442fb85f10e3e15442264a5393de294c4e68239017e28126c0c1bd037e36026b8c02327d201e40de81b31c45236e71e8d6d03ba233436588db1ae220ce01181210506080c10291eb1066536c75e4833840607fc10292d5090a4be441988f9175a2b6c31287a9003e08f49f4803d191e053c7034d719ada233471e81dd11b60a0c10181ff0ae215fc102841d1ae247ac00f8ec1007a4b5424284fd1c1620cc56d8d1902a21ea49f44d71919a38f46b681dd11b635c43658121083a0a0c101820523d6007c01e865b1d9a380c6fd91f89c6717dc34a4dfb804621f444091c70f4e4fa403c81bd1b0306cc6c04d9590fa471c96a4d718d96048414193a31ae13606101820523d64b547114d7180464fa4087807d037a011c0d984951bb1236e09086cb1b86008614188db083a080c102861723d6007c6dd8021007a368c6b893f100f206f40d98da69ae31e8c3d391c711024d9c98592ff1ba2373431186270cde37546d786ff2489236e10182051b7e189402591eb1b76009c46d92fe9acf160c2bc84969023015c44941dd83ba391c1a9c203040a47aa0eece3d10220a0c0ee87a711024f7a0eec811050636040ee91c729ad077614180270c0620a421692b109a239040ee811b27d201f40de8353009207fc73f92dd1bf50d4e0ee828b1acd07760ff8da31ba20d4c0c381bd03ba01fc0238da69acf07fc100811b27d201f40de81c70096359ca38818706a638ca6b3d1c51c0d20466c086031ac235e4015881104e209dc6b894d510524ac46b393e11b2953568ef8d990c46471c43e86e30ca1204640886230c4e36646b8828b23bd20460158603040607fc32b881110fa359c8e3842d256213446ca8353007a062a6c0c603040607fc1408d810cae204443e8881238e1e9ca6a8d611ace00ac21692b109a2365401e8357031536061408d8129af21f49ef4d818c4a0a041018205238e20a4371865911021e9ca6a8d811ace00f420e801ea9ab07449f841b38406080429181b2a5af188c32b52ab8096012474691c51cc53c3e13882850d4e3a12780c27903a201fa68fc7531a3d3b9e2c185790c6a18e424b4ec98be21a5274bc76f196139de37386609b974a8c6c6c7eb1076111a466c8cd1c7925b608f848512d923364668e5680f3011c0df8078919b0ebc1e082d5119a372c6b68e77006a391c15e8d8c9cef00cc6b04dcb9b9636aa6f2c473092a3b8a6e5c11b057a01bc1d783c105aa121c097896c9b1b12246084d7588ce3b32472c4671b75238e2d491d691b74c0c03e48d7808e06fc96b426b8c7609aa3f2c2df0c5a012419587e504b523361d783c105aa080c1db820511ae47aca728d75003e107446d88cd057a535c6e68dbb1b7e36bca6a82fb05be371c14d8d6108aa238a466c41d078207fc1db8dcb1e1e3b247738d8d05f639dc16f88e5017e23326c6c62b005609c4146828f1b1a3c0408d8455009601f4369930325fd236e72b83af07820b5446d94eb1bc939a620e84a09bcb080c1028dcb003e106ca6c48d791ae35d66d98e97075e0f0416a8203040a47aca72801f1d1210742448e8d11f2114c22a8e93053635d246bc3af07820b5410183b7040a5374a6f94e905f253b48f594e5003e107446b8daf1b3e36ec6df804f2556114c22a8dc70536358246bc2bd11ae236c2448e6905ba3792a76d4dd29d95396101820529c953a6a6f83af07820b54a7454ed84e253b46d78277274a371aa74d4e929db) (ReplayFast.packedGroup 6 0x46d26ddc787239936de2d2858f0b91158e6e28dc30b09145e28b822086cb22d43ac87550ac60d943e14db386fe0e6a6d7c49d0ada173a6d5c3e104291efe05080290f7d369e2d681930441368e07c81269b3f03741114d898b8203e48bc4d858b9248043ab4d818a72466a6bec5c308021d8a6b8c6b501b5359e2cd820c9ac301949324a5394a61272675c0b70419294e9348067092d25ae33b86f28ec30ffc35b8760927f10049a4435b874a0fa41ad840686e70fa418382a3080e0e9c1adc35b05cd092e01c82d304950dc61b983a106e124ee939822a85a3185c168824691f3017409b81db036d228645088f9050609f47ee48f99fce09d47f048a19e4e3ca413b8f2a90d3064c0ca8b4690232e341898ba8821f080c102810e8f6b148439a425ba642096a3adc06303751996031810a8af3180c234889283bb016c9204043808607740308cea83bb010c90c8edf24aa160c2bc81230931010e6b68e5700861d4c0ee8d668527019c14941dd883a077410182050cca019c00f46659cae010c31c860b1cee35f200dc01b0bf90d4e090807c83bb003c01c80208307060c49381511275060e0ac81531239043e01c801e81cb01244494043808600e472b81ff040a0b4c06c404386a60084072810f00ca07740c180431b5e39b49e78e7a80870d4c010810f00ca077407281830cca018c0218d710c4e1d6c5298023004a36cc6df8da710d237346d18811114218046db92cd1ba11d6e3138021008635c41a9807d0f4245fc9bc875b05be48c4746475b86a6189c6b892311dd5199601080431ae23a4c6e38e731e0a008c33241dd8042043c03280e51ae237943ad8e931dc6371c739802303b91d6e1a9810f0eb6379472b866f1ae21ed4312923114a6185434647b586a6039401080431ae23a3437187b490d3371c6d38daf1baa1184434475b8eb6008c6d5475b86a635c4010804301ca043c03286cb0f6a1d6c749845b03ba39ca3dacee31b7e008c23993d88eb718942308d7106a648c22f1c6030855060e22d84731dc5043e96880e580de008403685e3053e019c03580431ae21d6c08780e508e637aa072c35308e6371c7158e7311f2008c050847101ca3bd43d0818300f23832087c06700d601b40218353021e371c7158deb1ce623e476c410f80ce160c2bc849d1cae19bc30b801b0c7e17f4033806b00da010c1a986e3021e377c6ec8d9f0c4e008c03e87a10f4e45fc44092a90caa37d430086ff1be5043e0368353021e1e848bf93371c71043e0878daa8eb70edc0108067078201b417c806b06a6395c7318de11d2636cc70e8627004611cc9e6810f1d361e8c3d087a70cde18fc8e3917f11024b549548e891d4621ac74f86010caa1b2c36f86c90eb63a9a2f1c0211ae201bc1a985e30f6a3a4a2f1c02100ce01b46b8806f06a6178c47c87b588e6019c094895e8bc70edc0108067078201b417c8d7100de36ea1a9ce5704e224fc1a98d85085200840368271127e0d4c21480211b0a01941a985830af21284337893f04e20ef42bf8d850c8225ac9f18d6105063b8c6f58e2b082a012c08a8617085200846e3801b001e008c050924504920d3c1a88e0d0e1204c498e82d701d21ecc3da878d1072178c75e91e71d89358649f82711bba38747468e93255618942218617085220f40108d711b661ea4007802300f63c3c0df8dfe92d725ac14282831d0925ae6c08e92885300e4214493f84e224fa472d43323bd0d4e1a98d6c8a9b076c04944298c2e0b4c123435386a638e402f827112d600821a9c3531c8209cc71e435384e215e42bf8ee7037a079c0f681e1243a10a48ef88e50a5e0d4c8ac8d611c2e392c7278df91c8e397c02a854c86a707b42bc81e10afe477c2978583269a0d4a214cee703c207b413885790afe10a46c4860b1c064d32214c4291b1149060918020a43b09c402d805f00c236242bc8583243925ae169896aa43b4d142504ee79dce4866007802f004147e630593aea2c3080c10294e29dcf09c404c85830af2487276fc5830af248740104edda4764c4a76cc023021e028407287a09da709d416e81c506be4fcc92082569d9b07fc1028ec18072034a75ec45508853ac601b80d89d53037424c45e1850a071404040e584621ec48bf825b04ae03942f081970f1139fe2d782229bcb116c6f24e538bfe09f432a4e239b2a1942705c59b07ba1d326fdd1710815377674984611d19367603693c49b33207c2034d91a2c2250a6c4ce3d1ca609dc71c4d859b0a398c1418e729b0b09d413e8e929afb160c2bc849c9af3116c9e74d7585be4bdc95a47bf8f7e057a23fc47f102d35c60108e3d1b56044408d8ddd00b635b26b0cd711ac2114c2348ede9ae33af4762845d1d81358677184511de933ae1018205083a00cc00f49a1883a125a4b5c03329c9001e2428006927f182c773866691f337ac16e8e7291cb080c102841b006a007a466c9a3127e02fc4b5471f8c2a4d82010c20504060084019801f0e3e36ac10282030066007c8f58e47090a539a38fc41d1c950a4e1e083b7040a0804085849505f5077613a92c68043233471e802103ba0a4c305871f1acd1eb6373868c800f113c01584b92716210c00387ad01811d4e305871f8dce4862214c2710b0615e41a9d345092d0a4e10181ff040a08046e38d891dc6008c090845b082a)))) (q (q (ReplayFast.packedGroup 6 0x9f47a2556f8afa15bc27e556daa563d14829827d20f955ae0c781d4aa7718d4a9d5569a342102a28bc4bf0b5a145a9fdd3fb03b155862ca9560aacf49a40079256aa4f54fc0179526aacb069c9a355638b2a0f3cab0c1510415557e0908f44aabb1b1413682f8aa2f545c68845758aea556e06380acaab30f746754f5784e63d5aaabd275268d3f7e1ee91929f8f3f7c1b18fc6aaab516caa9d4210bf9367e2d68d9eaaa31b1c4729300aa9f3d6c7b482771f2555363e481d6aa9708ac0319178aa930f7c0bd80cf0421551e049953f00620842aa2c8a72a8722d46ee5541a0a23f3c172906eaa7f00bc0494d7baa7a35ec1408d8aaa7b35dc74382851d2954ee31b8766aa73484493482d4aa6f00bc04a53fd8b724ff2a9ac8b91bb954ce31b8732aa63016c04b952f8022042aa96c4cf0b0945b62d683fb1bba066c8b6552baa5609ec13c8f4caa57416c1428f40aa5305140fa55158b8208aca8a9178a6470bfc99182f8a87b017c1364375a87a0dd2a93c01701a520ce30588330d1954962d58ec4a3b70aa41fe91daaa471ad437a55219a4e15246a552b78b424adaa1cd4392a41520e2d7920ca63f165c243874ca63b4c74a1c91cb04ce520c034931eaa43472ca41849aaa3f0fa41c0840aaa3b170c20091e0aa370f443a555198d6a1d9aa8bca6b07162f228edc6b923b50e7e1cf8406aa2b068c93a5513856250829fed3fd0a595446a388cea8ecb1ad43b2550f879e33aaa86c78320e9542e02d806303e154261dd93f6aa0f1e1c83a4161a4aa22fa0aec7830de900160b0800502b945b68b68220aa0b05e419a94f2aa07207c20654fd87de53f28f1d47f23c639fa6e8c1a91ba154068d78d66a3a71b1c8e954ff8b0e463a9b3c5af26cd53f645388b31baa495299ac1a7266953ee02d8096a9f319fc15182c0a9ef51c48c954f580720352a79c1a3285d49d60829274a9c70dfca7142e7901a1fdc127837f05cd1d962df8764a9e307e40f9805d012d53be69384a71a714cbe99784fca51b1544261928ca9db0fdc1115311a2ea1d328cac1072621040e1018335232903f608180fca9d71da490454e9847a007aa73c0df07ee48d2134d48304d153967e8948320a5538e1279052a9bf46bc8c254dd816a3f9ca51d4a329b71fd43e9541f97920dfc67042e7a83e0e9417354d98482495aa6bd269001e499aa6ac70b0e95534e29e8d4aa9971c641ac54ad82d205ec00f549b99c20e045355475a2e20872a38d1a10819519e8b8840ca8af38f4280526b87c249aa9b6d17104452cbe1f583ed165d47868f0806526d9513e12790c8a70f0eec1d683c1270d50fe530819b13c503f607e801e9cd3059400f4cd7883e39a25a1ca2f19ae064c5a154338b261d3aa15c3370e111f2e3e58824981b19fc60654278b2e166c57451d387fe474aa10c4770ce9504e19a801ea81f0f6c2cd8fe7235e1d32a06c6211dc5502e3e78fe6a7fb15ec24b53f785f64f6417f53f38e7a47fc2c286430e06149c39b53f1881e4f3c10b5387a70e0f1a9f6c3ed07d22d0a9f1c0392749034601c80d0a7b3019413653cf806e03529e6c217081e00dc93353c5a3420e6a9e0c31d10ed4e8e11b8396a727483c7cd81131f9d4e2e08e8f9aa3a30ffc8e85379866e0f1a9b3c0df04454d960cd821ca6c317b42f487369343107c4d053499bf6483299bd171080d4c8600e81b6a60b1c0c2fe52fb8b7e1d7a97cc67d217d4bde1278f4320a24b5e02f8266a5a31da48e652cd81520ad2963c7791ab14b062e184010ecd4ade0bf82188d871b0c2fe52ab91121a92939c313241537ce2d08df2a4e30fa48d152558f3a102a920c1450e16140291ac5ad044548761f68222a437064410e487787a2482443b88b307461e7420652198fea528a909c18f03e548061f08e4ea337066c2d68220a2b319f4a3a4fe78b3652d27f0c38b07353f7611f85fc8d571aac35885fc9e570f842074f298b721272793c6ad0d6617f2787cdc328553b4e227938a8d2309d43484e5380923b4a2b0c6271ca50c062b083009e0b0f44a654f0180923c021a2c3d306893bd622c92709dd718949e04ee7851e4f1a771c46525f13b7e23292349db3114c95b4ec587f2513a6c0c5a51b013af630092d692e30c4c4b84ea78986526a751c0f3295901e601280789d3f16bca094e9b87c2509a746c3d5281d3a2613d92129d0b013c9b24801846a20023cfc2350f3d1e4e11a8792866708d419947c583821f12701c3d91c0537962d78de49bbb0fd46ee4d6787ba359a73dc05727d906ce03581b29cef164ca2b4e7388d64b02736c02d26cd398e1ed94669cbf0f8c9fe4e4f8b425032725c277266d218602a88609c8f467c90d4dd18b823742125c617049538f602093929c730a6c9fb4e2b80da456270ec3fb22de22d42d78de504421c8c0c7852e9c1b0ffc36182632369380e2cc94d29bff166498d94d28ba716dc2aa85d29beb166420591a129a537ce2078217014647526f5c5af114e22cc8b788b50f3a088ca3f82e1241537961fd87569bc30f742cd87cf22ea082ca1091849bbf164c0a883dd041537762d5940a9bb30f3418e84069bab16bc8b788b504420d8c3ab4ceb8b3233aa6e8c3fd021208ba6e6c6430a4e11326e3c7750b4e17226e2c3e3287d36fe6df85fd0e7e0cdc8ca4dc3819a51e26dfc2630d66) (ReplayFast.packedGroup 6 0x58c4b1689348bf70f84acc8107020259a42fd94f4acd316fc35a87672b32041c0809668acd72c3458b831b129d59a61f093f10ada268424b94ad0c862974108873701aa00ec017852103e2422c7a5900120d240840908467037e24b2a7ad4ad29ea0842accc6b50b7e1d9cb0e8d6107c21ad42e2959928f20844a1f855f02f63d2c855906920b23e8c21a812105be422cb33c48512f95996681854519e158fe1cd881d103e45bc8ba963f2cc72d84b30d2091641597e1bf8b46acbb253c2558b4cacb7253ca458b4cacb3290c2a38d02acaf37ec111565587e2238c4a78b4d29162c5a891c3e91649435687590d505be448ab29c4b109563142b28c30506122572b27d4cf12dd59361cd83cd0816570418e83ed1299592e2d485a516d5592629c8d02ac8f1ad42df805b1342007ab22c56b0285590e4b39636ac8315b4795563f8b524872b1ed1d72c7758ec5848307160d58ee18683191621475e2d483ed23ad58e62bd84a0ac3b58748c3495b87160e044ad563794ca14fc524563586b21bfca65561dac3a58d42df84010d6a1cf4b1b89a124e958de1f081ff066a05a41e382cb0421532eac494caac6b5524b0e5633895633eab18c381199a2fcc9e0899292cf15042a38d4492af255c4b3831912b12dde18e831306462ddab17d62707022fcc61f899329163332b13c9352c4e58b652a8877140d58ae1918810ac530c4c18e8bd6ac4f0c4c18e89f4ac4b12c42558d1cac4315046855321802e4c82b0ed62108021ad4960960d0b7e461c115954b01fe0f849f8961d0a521762b10d60d07c210048c380ff27e216fc11586b52582473c0ff81a908220ad49bc96210e6d255e183830d12ad588e0d495150bf617d439b56218c861762b0fc30f060a25a2b0ec3e1036e56d40b48210ac3730c44c58cb529162f92b0cc5a11cbd585eae292c52335585607c94bcac270064007818aac23380c8d0958cac1f02440964b7187de0fb45b8560d81f2461a161c681017e0b0aaf4cec5234e45625b4c32d2bd12d0e5b48b42a2e70f448b9552f8c361c6a753c5a11d4d50fe02d952f012904f609e83c68eb74c143ad4b9da60a56025b4cb69287d0dee1bd8b9d172a0de45d2560b819e58260b78210ac0f0e5484356058066024a982c01d0032042a8ced19d260a1612b01c5bb292904f609e96018e0a0ceaaffc10705f9099e13392d700d207ba413c8271bb957f61e883791cee22a68c888a8abf7066c93054b7a96e3ca2afcc27d219d57de3888d4aa6cf0fe49b341d38322074c11055f5848a3e72af9c2e5219d0d1e1e58346abe316e470e47558c5a18c43aa55ef87a21d321b5c4831a350b6616c836aaacb49d4ab2801eabdb132c0a183bf0b09489e3219226abd70fcc1fd8ce2abd30a8c1e98802abcf0f5c3a74d37a2ea4562610c7f305813036610867d1819308669b8c20a2e71de48b955e5870e4f1474655e386f24cdaaf0c1e30455577e35a92c0abbb19bcaedc6170d1957661f89408ab7f0f74adf51bf87aa57148df9488ab9b3444ae68ce0a9070feca4155d78ad24cc293fc3ef24fd575626687089e43047c0908f20ab7356e467055118e7e0ce41e351e3803a034a8dbd16f116a478a0d0c7110b26054c8db419d879e5442004c1a100120672ae9c3d722b146beae291af1ced49561ee9254aba30e1cab48e8ca4ab22e445f834324a9573e01780d28d9317a436455cd86f232aaac5c3e907de338aa60c6390bf94f5e37f94c10e650e96ac587d086870f741a142ef85de4f5a15fc3a5057d0db6391836ca4c30fd439392611bb9464e30b9192ab9700e4ae4c6110491464e019824886871f3c8ba919306864612a44c1592911571e31d93d8ab8b0f542ca81590415570e2cd815928c957061f4840aa35b0f742cd87cf22ea46b28f1c3fb23c555461549550ab7f55648d79158a3370fcc8cd5551aaa21b1c8da51ad9ace46b43a64cbb80824e5a1bdc37b19020e1465d437b86f60dfc64555bd85aa4ede01c93b68a37146c83455bb99c23574adcc7271aa14fce36393f2ab6f045c7a154dba9b62072361c3cd05811af635e86c2ab6b56d49a080d4858b0f3416255b5802e003c06a4dd587ea37543e655b38b5e0fec11055b187f6375273fc3fb1cfd56be1f093e4ab4700ccad153e582e24f94a3c5521aa4229aa6ecd1a11bb1526ea4d8d10a907102c8b89482ab5b09ec7ad4d378d0a34da5b4c19503222da2ad5c69901ba0bf2a40d48105f956a62fb85f10e6d569e3228736a4ff05843ac4749a4fe1d22ad2c5bb0ecd05fe1f092b702fe4f92ad1d589048d568693f82c6ab3f098c17e46bf8d7e1b142fe468f8be21a3aaced55d2b3701a417c53f3a7e612821b3c3f50b5e37941b38220a6f31cfc9bc555daaba0bfa963d2c71a2156662df8a532b2f15b423c93f0ab2b016c04a53d781524f5aac9cd5d0ede3442ac8c6ff0cd61c62ac2d5850935563e2658584ab1b0f34206558b8f920752a11c49d093611dca1153e5a7ca562630d8358ab0f17ac836558580d606da935c47901a93f7693583371fb9074e3ee87c903a5560e34c86f2a9b722d46f2545da9b60b12129c3ef0ede1032128c25304a25172ac0c063036155fe0b69274aafb05b41ac557b85460afaabcc07103a555de8c8840caaeb46448c255738c861ccaab8d2cd078d54aea95907d29ca)) (q (ReplayFast.packedGroup 6 0x1c0c43b83df0526125c8ab857b08f21d6c5bb91ff0cca14d25bbc72f0e5a090c2fe475b8d6a16fc00289a10b8a168c381887707be0a4c24b84790aae2ddc8ff87672ace042c3ad83b507ce016c03282d512fa19dcb3296431e0a0ddc0fb4b778d6a16fc00289a10b8a168c381887707be0a4c24b84790b06455c3ae936116ee17142ab95671ac2042c3ad897d00b6590c0fb834f03e10a4e35a85bf0e7a019c60184491b7e47fc8e5953905261324a2d4dbf8e7a566476693e49807019c2df873d089a38ac321829323fe4c142674b779b7e5542445d0ab20b241a416f888a90ef001438185c501ba1ad42df873d0ed2035c43b91ff0ece0edc601849724fa15ec031805b00ca14d42ab8e4f12fa07dcb32837716ee58fa601d30501ae17142d1858d091e019c8e58493099e14744be966524d212c4255965315b6458c60144cf889a17cc26748778d6a16fc4d087030ed2001406e873d0b8a168c06b959922ae21dc397872d0bfa484430b86f0a4231ad42df89a10e061da400280dd0e7a17142d180d72b32455c43b872f0e5a565a43bc0d70b8a4d842ab84330d2a25b4b3292112c9621dc1f68223096212ac3ed8adb2816300aaccc0670c8600849f2844ca3c305940ba919485270a4c24947038b8a00142d185bf0d6a268439e820125821c0c8f0872f0e5a4f94a2d91570de2565e30885fca3c3100438185bf0d6a26848f0957784825452a67c33521514cc61f48f04a3c30f7c08286b5258210042df822b036e0cd409b93a32c691c0e2df84010212478435a810501fe00144d087690e0652ec99853e58a4e124a998c0d70b8a157c4be96652c4e4c1e2a3854b1a451c0e20091e1258256a49b086950de254ec3338737066e1c0c727823d003e4cd4854c1650285393e2e2855701ae393a4b6d0a920d23e8c84582bd12d92c1e18e8b0691173e8c85590a70d4a222c8e393db25aa422a727d64312fb41a47d190ab20b2047c16f897b094625f2002c3e11c9e00125bbd62912e60c1c4c14b27a9162d82475c8eb16ed17ee2fd858d0e51074e8f383510a01001635a800503a6126c2df849d08f2335c59386b50b7e0014b20849ca31b0f840ff905da8260f1a444c88913ad2c9ea5680610259254e58b965b164d074e2df86b5000a0f840e993312319253617082dd20b921de5b08b2112a6593c43b83e9129949a6a6789b2a42317149834ff987da53526bac7292c352dde5bb961f2ca22dea5bbcbd1170a0c6c4bc495787661d9a475cb7712ad074e35a800511d6074a4bbc5f30bd21c62475c5bf19ae127424d856d08f23caca56844b2c85074eb0e85bf0d6a001436588eb056e47442e2849d093615b42af91cb1e5642ac8348fd320b2051408c82e1009e35d44928977129625e413a827307d216a40e948eb8b7e1ad400283e12b2e1272002cff92cca3fe400295992a92163406e873d0ed24f9447183f30e520f9c47592109ff30014acc961d2c5a14dc7fc817128f2542cabb92689ff358b400295490d6a16fc39e89a11ff20ffc908c10323293fe629b80052b32587435a85bf173a3fe403384970af614b4b214ff9ac3a0014acc8b9d0a6e0f842df921124d23fe410b856b0a5e590ab16c0052b32163406e876923ae4f92accc3e10d6a16fc06680f501de2684a568210aaef0ffc11b9550a7cb58742fd51f180c6016c0fa4ff98b7e1ad44d0927d04863fe2891c3d12aee546a7fcc3e103fe1ad43ae864326f25552394c72911c52c365b5853916cd226e1f6888987d6448a394d1d707ee0fcc61846a18e521a84189832316111ca64a5894f061a251a350cb27061e2c322fdcb610bcb12ac4aa4005ac3a1ad42df87510ed217ec1d983e707fe1d74acc858d134203bc07a810d01ba0f8410386cb067a47c40de817128f2463495080c90ad615b424b91cb2caa4f94b1783770a6e58b40c780052cca58ecb26821c800b41cc8378ff920a23d0c314802508e2012403d87a30f421eec444889b000a1a8429c85e50e5158be2e288e32c5e58f6b1e8b0d164e0c1458b5655871e07e414f929703dd58be83485570a46050c00f51f1934203bc07a80dd2c5e5964a5691f0ac9b45bcb2a51f18b1a0f848f88f2aac5f16344d085c511c652b4795856d092e472c2af90ab20d241644eb82df164d56662fd875d07fe0f9c06e961d07c21ad42df87690b8a1634acb94d728f2085c5ce856b092e472c2af852f2b3242bc81088e320b20da45a35599acb2259cacc8a072c5e5932b2ac81d29ab0f4420551f1a3e2275c2d482230fb645bc8ba881d07a2102c1bb94d506b147c62b585372caa14bcb27818f23e159564b395992b1a281a4ebcb21060e275c5958b250d0a0e047824b19929212ac58c51f1843a45bc40e91f0ac9f2c84b3191912b1958c68ba9208ac37586cb2a8b26962358c45888313129158c6183831d1295566640e881f22de45d4b3185a9044517ee35a85bf0ece56642fd562d82e251e495081f0ab330f8407a80ef134252b479582110ad615b40648497003e29749ac54f5889a125a2fdc5fb0a6e1ad42df876707c2565c24b8a5d29ea05c4a3c81f1014600bc06a54f58d6a16fc1f089a10bf60374b0e87692cb253d44a985a907da088c8b7881d2b32499c1088169232a58bcb2696292c9d56661f0817b007208424a9cb21063a533c4a954f5ac7e) (q (ReplayFast.packedGroup 6 0x4c022fdd1e72961074e1a781d289db13b435a849b215217ea338d32f09fd17ee2768005052617ec45086b5093647142df849d0ada15ec17e867112c205e4621896523ce140c1a8956c988704644b649618d6a126c2e2855d0896112413686b50b7e127423c83972ada2594760939291431ad49d8849a8bf713b414985fb0d6a16fc24e84770ada15ec24d86f1299a1a548e88d9d11420e5cab692231b7e4c947e948a182f2479c27e46719f9e22844b045fb8d6a16fc24e849b0c7254aa276c5bf0d6a1cf427683ff2602041c2fd86f123be19c24a4c949063259aa338c6770086040408389a105f619c4a8845fb87fe16fca9d93c889db13b406e8c430ed217eaacbc715098917ee29b85faaaff0c745c15577ac6e15042a58d24a96313f41ab84fa91cb05b400f44ed988613b498083ff0d6a52c417688e4a9631ad414984ed020e52c437883ff0b7e46d417d86712aee125c2bd856d299a1a52abbc29309da041ca5886b50de20ffc17d8671260216fc4d086170eb552c61ff85bf0dda54ec13694b0aa57199c2b6857b0e2e183c27d54b18b7e1ad44d083ff2a76544c8da8611274a38f42fe81810e2a1402276cc43002253ec35a826918860014ab384ed052652c40bc81d3230552c606e83972a56488e6df897c89db310c00295670dda004435a85bf09da1d9c1d483b505aa4e92008c011001e042a276c6372791139e27684e6988710042df91790d6a0a4cb1392c1080216fcacb91e70456125c8ab89a10b8a2e1c292855d26c255dca584b878ada15ecabf84fc92f72e1c4bd8323061e310a4bdc997061a25ea4b0c961170d2e8e8ba9222970f257c5c383131745565e35a85bf25821004acb56278b7e268496084012a76199c38b860f2b2e125c2bd856d0a0655fe0c0957eab2f2974115557d87be0d62918c7152af92dde19a814314ba1d9c1d483590e16546a165d0a716ee188485542938b7e1ad414980050596127423c9231076f04b4095808d076d3f4e8349059214e3f4c76f908aa7cb0ea43b3536f8f9e33ec6008e0315b148c635a82930596126c9d88e698de210a40954b4b803e0ecc0a1488b95c2128c5754889806e39a2293c23d076f08dc06c42cba4620a4c07780f50b8a00142d185bf0d6a268439e82cb0ece0edc293855f0aae4f9411e84970af6565c00f45278d6a16fc165876707ce0a4c91880fb01f203742c687691696024411b8527092e15ec295964311c641a44448b548a4f001414980ef0d6a16fc1658767169648c4048808d2c8e048c1db80f501f617142d189a10e7a1d4436584932396149c26586ed2c86222a5a5c293246200142c1c0ef047a08dcb134527876a1bc4a10865d0cbe22dc26485fc85971d74149923101de03d42e280050b4616fc35a89a10e7a0b2c33b804326de455ca8842cb8d6a1bc414d86b50de2197c32e85c50b4616fc4d0852722ae0b2c39685fc859716fc24b858301ea03bc4d08737059604ba43ac4a31695149e35a86f101ea16fc4d0848f116e149c39688750bf9589e06c812ea7cb123c9f255118c2e587434a536f8e7a4dba165c03901b2007c1ef82cb2a2148c62df86b50526268400287690b8a48c4378962f092e455c2bd96272c6a157c2ab81e30a6a1cb439786170bf958d614986b50b7e1da400292312c5e455c378963507be58ee30b8694ac6b0a4cb1386b50ed20014918962f0de219dc021829302461ad42df84970af6455c8f4867701de03d407d80f901ba16344d0810d0e7a1da436586170066566434a8099003e587419a826907ce1d740a1940b0a560784b32964b06b256dc38582230fb645d4a8d562785261ad49189626ac5f1ad43788677008603e406e85c50b4616342df873d0ea21b2c24791c526de1d9c1f393e52c52048c44596652b6e16a411187db2c5b45d4af756298d6a589e378961f885204ba9f2c51d0aad4dbe249864327ca4dbab0ec3df059a090482e561b84fa3b8aadbd5511e0948c614980ef01ea03e42df86b513421da437691fd2762125c2bd9230ab3300c47348098a463037430886670c3e54ec31b863b07520ed41f3923102460b5471c5231821a17140978039003e48c42af85572b2f069429a52318a5648c4b32964b2c8605940fc837729aa20748b78223161948c683490592132422c7a58467004e09d4918555196aa597c5875539a0da41942418b60a817422c82c90991f46015c76952118e5258f24a5c31d06462e0a49cd2831296254449c894907d658427cbd2111f2d4e2e0cd8c30a423044c08b8f1aa15301847d4c033012d3e5e7cb811d1e4925b6adb8fce8527001435a82930b8a16fc24e84770af6126c4d093db1f5208dc11f80d70d2a4e4c37892690c720a3c71c896d0bfa157c2ab9655066e14841ab87089f531ad414994810b7e1ad414993db000a171424e84790af6126c4d087510d9636747d482430482034c9c99269275e222c2af85570896508c291801f066e42a2164c5a9059208827d4c0d711d64e4c7cd95412cce41927d2c3ed26d93e6601994fa9d9b2f944c594b91585393e0ba816524e9258625884a312c136fe4f8854b1769300e292822a80173e8c7d48f9f1f4a3e647d6800b0af12dde853908b1dc63e8a43bc11f02423c6a3adc0670c8617f4396844c8e074e2c7a14665ac92342a149c5bf0d6a268400285c50b46) (ReplayFast.packedGroup 6 0x33fa165c5470a7228f2149c3ef224509a640d8824843f355c29c8d4e83a7169c6c2418190ee1c0a005c335001505b62f68e3280170efc19b952c800b16fc35a800504d2002c0b6849d08f20eda0b6c6b50016126c134816d0302022404782930b7e1ad40058cd7093a05e42bd856d08f219c40f193ac83031ad4005849b0b7e1ad4149800b02da17140308095030200d466b849d0af615b433885030aba1c5c38a942282db1ad400582690526126c0b6838f02f207bc8c18523252e38ac14f416d84d208dc35a85bf0016127423b826902da1bc40d8c23f0d2905b62e286b50526002c24d85bf093a15ec134847919ae05b494b855d26d2112ca74416d8d6a0a4c00585bf1f9e1272005c5bf0d6a002c4d080ef01ea09a414985c50362087c048808d0aba130c0e9849722ae15b40b686f1257608dc997416d84d202342df86b5134203bc149865d0cbe4d2c165850302da591a165c7150bf9087e00282690b06002a0e9c4c30a464da4a7441b184d208dc00580f904d203d407781d30122023409182930b7e1ad44d0810d043e125c8ab857b0ada06c437892bb265d06c635a85bf092e15b42bd86cb052a4d2ca0584fd2aee05b40d89424843f001400580f904d2037407d80f501de074c048808d02460a4c2df86b5134209c43b486cb09ce1bc433b8ec92576113416588e5003e130c0b69369031e29743b383a907ce0cd42c685c711160f7429383770d4a2d5410f8de10fb51a961bb89d722ba1f6c8ba8b768a4f1634782922316a9139e005826901de0a6c0e9c269046e00141498769025e02bc06c818100761404385888b29be359a085c645262e24ea005c00b04d20a4c00286b50b7e17144d0810b00b6215c0e98527071e15440f1808f24ae0084273849724fa15ec9b4919489cf016c2df923f27ca139a293c05b10ae16fc4d0855d012a50fc261803526024ca4396872f092e455c2fe856d12c1074e20092c12bc2074a085c269000a042c0518526821709a411b829304d2002c2e2875b0aba08f400286b50d4a05e41c781ef0b7e268429b80dd0ed2042c980919514ba131c24b915726c215b434a84370a061bc438a87288eb70014134875b046e035a3adc5c50d6a0014149826900161a9429b80dd0ed21d6c11b810a8eb7130c2df86b513424c042929369047a4652394c6ed0cba197ca8985fc82171634394810b1ae91a962df89a108024b040e99505047a49d20e9cc030ab9042e08583d11f363d0c08e893882172c444a9400b84d208dc35a8005052609a406b810b071e05e48c191f103e6023c0e9828d0b7e1ad44d0800b2602465452e84c71d82125a005c2710d6a16fc365927d14ba0a6c8f388e500160bb64d384a3135d002e08f84ab0015074e20096232581042e00280d70ed21ad414982690b7e268413886cb12ae042c02d8095287e060401a83ff0a021c5c38a81d305f60a4414a86f105964a5433b871d05da2d2c49642ed89622b84a0789fa83a70ffc39e82b1270e1a54a9d86f082171ad4149800504d2035c4ab85bf134209c4085930103a60bb413186a50e5a1d6c378867712fa233443b8b4b131a265c496838116112d2e2a58934961326349988996919b035c8358f9b1e8611cc08e88cc92fb035c8348f4b1f46429c43b847311991d6e376865f2aa51a96715957721323d2c8558d791f45074e1ff82d704e21cf43a886cb05f6074cabb872d0e5e08fc9c341d3a0d23d2c855905900921a9497792b482171ad414989570b7e042c03291cb24f9042e35a829304d2255c2df89a112fa55dc2618b9d0a5e5094033810b01521d6c0e9829e8eb71ad4376865f28421d6a4abc5bf13421004960810901fe04141158a5d262e125c8ab897d170e55dc0d6872d0e5e17f4218801e91cb41ac7cd906f281a41923f2d5a926c21a52276c03901b1131629f934e84d31ad42df84ed04d2127423c856d0af6126c4d082930b8a13147348639259e4a7c2818179030205b42ae94b3003d131635a85bf04d22e8c24e426989da1ad43f286f10cee010c472853701f609a407780f501f203742df89a105261da42c6895702f215445a5808b03da4aec2628b08969713b43f2962896133b24226849722ae15ec2b6869512c31c5c2814957872e1ca4aa8907d2102539483182df04ee2c22262c3df09ce1cf4b0e84c50eba1922273c5bf0e7a123c22684e70c86255c1ac47e591ca1ad427680ef01ea16fc4d08293000a1da437687e525ea4ffc04581e30aa222dc308849726be15ec5a587668fcb14dc35a80fb01de03d407c80dd0b7e0434365858d025e484415b93f50aa222dc24b857b0ada1f940bc91e712c14fd61cb87e58e5255447a2908129ca418c13a87e4a423163429b80d900761ca49089538a75b007c9b4c33526d14cbe34a801f0e2e05b42814ba39f9e0a4a472c8e50d6a1bc421484ed27ea1da435a829311ca03d4378873d0b7e2684077867700864cbc07c80dd2c3a479cacc83e70a021c2c9d685a904462e8c3ed53f5825e13b29d6d5b716a94cbe09793118c2e4fd2911c5a904464c443ed4fd3866a4eb2764c5e91d91239635a84ed01de03d42df89a10526239424b8fcf8af63b062b685fa91cb18e496786670e2e14040c088e4898b131438a945a898b19dc021873d2c3a516c1d9875d098936fe1f6840c92c30d4428148a18e5e))))) (q (q (q (ReplayFast.packedGroup 6 0x95c138952b0c3e18fc7008e711d223abc77f8efb06c21b4c16f82590fd245fc446887b0bb93806029846f04ad376e1b088a385be30fa39dc05304ae195e32b845908ca3afa32bc0330c3a10da222c61b0e31095e14d8e5480a70a5c146829b04e238048bf84451d6639d474a80531c5a195c772825726523c2ca798b768caf111414d8e01051a4dc473a4257888a0a6c1388e0122fe0a5c759828d1cea3a540298e2d0e7e1cf412b8ded009e3a14041861f2a5a3c2a12bc29b051a0a5c2228e952a0a10741388e0122fe3acc73a8741078616041e28577077215bc24a82fb1e0e18b416f825904ae0d849138f0a84af3c1c7638ef71d2a15bc2be86170c363c0c78484fb09aa1b3c3788c6880a7014c42f835f256a3b9412b95111e0d1116700922122fe0a5c14682710cae4f7c43e91c7088a4df43138e4b11461cec02993b9256a378c75b8eaf261e1254756473b8e7e15dc39e857d1c42376c7148e891c6e38d4713852d00ae1cec95a863d1c6138d63a08581078a15dc2b7841d0c86489ca9586170c36389471795131c693a2671483612596554a451ce4b0c4e228c7108ddb1d1238dc1b092a32aa7096471382df092a38c2744d3292496389a451c62727724aa475d932924963ab2222c271051a0a5c700865727be21f48e384450c3e189c74494e8888b09c414682971c02195c8bf873f0e7a228c9be8e4b2aaa554c910827122fe4ad439f873d088a1cec31e924b1dd9111628384451c9955561388e0122fe4ad414b95551bc63adc24a93711d5955561388e0122fe4ad491080831bee3c5c24a924b1de14df61468e3a9d130a3420e80330e821cfc2b7857d2a5617f4735861b047e3a047368dfd11f2076c09b852326f9228e39f873d11463a24aa9c6432a5b14a439d4e89851a393402b8e3a91470a3414b8cc71c76390c1b08e608caf399474386571d4a0d84663486b8a46078c4514657a2fe3a1c32b887d238e48843a08581078a15dc2b7886b1d22492c747841d0c86489ca9586170c363a2c74c95131d4121ae910932924963a3a32bd2e31c3e1cf432b8ea510d63a4429287349c030a5c146829b04e220ac43d952d1d2a3994743862726323a8430d86571d4a21ac74884f11d16472430184d1085a13d40168e0090d7189c98c8ea10e823a24745865910d618f4a9ec6d11d39195e31393191d42196432b86031d1654ac2788e91259654e63688e8f0c7e3a72a96c87b053609c49ef8e54aa571d0439f841b0c3a17f2a89c60509aa120c213551185ba12546f654f39cea0d841e183b90c7e53caa82c41d1cea3acc3a083c30b021cfc1e28577077215bc30e92270bfa3c2c31f836129e70bec78382df18654bfe37192fea9d318943138e6ea9cb180c3008ed484b7013c13b82dd04b5537e02f8033051a025a30cc61922ed53663ba9458a4f7180c229927aa99b01542888446a993113c241860708860004215425b8c4e096aa58c151074a5582a48c81f104a1f3c8ba884b290b06348c253b786a24eda282c05d00621412984d4fb0935008e01182752611509e024827500f949263199248a8430a6c214540fa8e2457a129c3ef0b56524412949ad86fe0e044f749a58962269425189ac896312c42558d1aa81b584ca4249a3895e12d44d14e4787960c7c33f8e46a81706441f982c8a7ff167c10c51778b3a153c8bb53f59fbe4b1411053ad863e56329b4c3d1063e19fca21958ca6cb0de4204534f8cba1bc2998c6c10b7e125a997ce770e22517a98bc3d5041509ae032826a92db25b424d4edf84ee3b7a977c3f326c94b9e0b394f2a56f1634a1345d38b3a174a3fdc3d529910f0619c95d4875f0f040218677075e0b521b9c7fb06e50d961fa8364a567113c973524380c6490a2eec6210bb937fe1ec8dfea52b0fd46185051879e4142912c5a716e9488e07c812c9bd70fac6f552038b4e480c2e44b778a462dda00ec01d01b148461f783eb07d231027bbcf7708ca3e2a8f8ca070a8230728c1c3db0e95007600e8184a2d70f6410650cba9fa4822855c017001e0362837cb211c0629fa82cccc70e4e3492828d56904191ca60b287289fa716342e44f579eae434413a8f6a9eaf09fc7ab4fcf9ebe432c13c90e69f47169c2d485a516d9369e1f68da69e4b1f3c6b380af07be0b541dd8de09d8337846b383bb22d539a61f692249b0b16a41fd8d849c6719d44b24df585c239fa6bdc9991af348244b44d759c56126a66bc0df29d9310e2bb85810939300e375849a974716e42964b878ae658e25bbc06b08992d2e32385fc962316a43e6916f0232088a584ca730a9634aa4b6cf29089919d64b68c4302423c92159c2b30ce92c1e2fe82ad2aa9275e40f8408936317a422649ab82e207e24d4c01d002603524cbc3df29b20b52496c92d2a7925f68f3850092c315dc2c0849692af12ac2588ada92a70f8495b4949898e4da24a3cf4320d609f4828493b866e565a49cc3d91be924b66bd827f05063aca472d4ad081d0bb6b1282ec919b0f3c1064857acd6215c191894884a70f441294857960e251a40dc9b1094626a23adc04b1db11ca62658fd28e071c0c54c831315251c0e18e830915511a9670187d711664822338d20915d5171e2c585891355160e26694ca8a4f47a437844e78c264acc34a43b78c1e10e219ac7271a150b2e1658a3b0a82) (ReplayFast.packedGroup 6 0x390a08dc11b1c990d4e013921686a31d0439f841d16950d3e75a90bd1e26196443e8881238e1e9c73985e11df20d5c717411b80a635bc08d8083051e395208dc08304e21d0439f84610236106c30e924510d61964371953c82371184312804b01060a2c138834f06a23a1c7558eb906a608f411b92ff004e22043d3807d021a046c08a8db924ce378a1a8c04b04e23b641a843578a4a09721a9c73f2a5d0d461a78ed506a206f40e881cb038a3b0c7028e2509ea21521a8c34f1daa3a2c2308625009609c4221883d10761ea4440807f27d2223c0128dbd1d9638141ab824a869f09c423086250096195a12ec73f0e7a19143984083810638ea12cc24b025d020e02983530c4e0974041835110f6488443e834f1b2e180412c8d870bba360c2378d970bc6366c37c841d1b0e471c11887410e7e18bca9585fd1afe185c20984d51b1e21c433c84268c5f35dc1e183b90c7e0bec6c982df18b1178e39f873d2ae5177639e805708ba18bc92492d91b3509661a9805304ba020c13886271aee0d4443d917f1c96359412c922110fa225c2ee8d9b255235ac2f18d8300ae4eec6c1806303ca0d3c6cb86f90c020ec42b7873d259235a4207922f24921c9c5398b05029e054438945e38a4612546bb83c307721cf417d8d9305be31e43938c6c84b3096495182df1146360a2eec73f0e7a1ed48d58d83273a364a1a8c25d00a6020c6bb83530c4e09c437186530c020d3c6cb425d86a609741a88461009248a21a8c25d22fe21ec3f587a70fce471c1a98627010609c439f83510bba54ac2f186011d4211cc9ef4351869e0d422f1c4730caa1b8ca9c4351a9ca11cc313865506a21b8c74543518c4e195402480270bc612b403e425d86a611cc041873f0bba0d4c12e83510c960124138835304ba38fc43d92b51c963b3c6f3849526e23afa325c35304ba38fc1a888810f4e009c090942686a3539413893e6869f1cfc2ee425d9c7e01241a9862701060a6413892b50c961b8c090825d06a20d3c78a8e130c0200941e2c6552606509a12ec049256a392c6f8861d0836189c12e87410b020f142bb856f0e7a1b6478b92271dda227c01180811b9e092c788856110f6488492481951c62018c370489f8f42488496c92488db3012495a8e4b1be254ac39f87232552192471880670dc2373c01187a711023af436c46e18092092c0518f1123d6158409b88811c261e9c012807c8c970d4c725952b04e2189c024825d01061cfc31e86e1249a008c478889f0c963af447d8903049654bc6e949038e7e54bc78948fb8c3a1d041a882370d2a3c4a44fc35304e2020c024889f0dc123c602480231bee375c371812100fa020401281bd1c2a0d3c12590bd0ac221ec91092490a0e065471b806323d91b86a95863d0c7e392c39f8de91de24aa40908e270dc21e9c4408ebd0bba3bba370c0630092008c03e8dc1004a028c9f78e088db354bc78a464b8db215822eec3512a5d0d4e04182991ca9077e3f68f068107192c72a88f11c86020c2bb857d0c2223b41a9865d0c6e18d42ee86e10a561a6c0ef8a490f8b331c1c08cf083bf1cfc1d883bf0aa2077ca6546e18dc21cf46638d2b1a5234943b587271e311a6ea4e8cf08bbb1844476845b0d363bc21a9c61111da23c4721808300a61d0439f952b0bfa23ec75f8e6f004e0d4c2ee89030f8a3bc2481c73f0e7a240a1a9ce8f04e21cfc39e87331cde012477892510fd61e9c1a948fb91f6115448048fb8e7e1cf447d87331db523ee3e28e6a91e3192c72180531b1618444788d731aee0f0c1dc86370c6a366c17d8ddb1b2523c63a0873f0bfa23c447d8d9a9207149439848fb8e7e1cf439948f18f8a35ca476c7410e7e1074a60464b80a6192c14f48a3892a364a435c4610096227a3c5c41d244d195e3c593188913122421542578ede094a041c3b900a609c41e185770afa0a7c12b86570c3e197431a863905f614d40418ebb1d063a9471b8f1706be228a041cf3910d6020c34dc3c307720bec7478e6f1bb63bb2041c3c307720bec39e80831c3639f41b18511187e337434d8cd88107020c1b087eb107653347188c3f05be387a435c3c307720bec7438e671c423ab475b83690a2221aa3f4c76f19d1195e029829f0c22095c3a0873f2a5617f420e86570fd223b46cd8ef108aa3b6a476c8f106c20da471047e99ae639bc22a8e6a8f8b0d8447846e18e7a1e0232bc5770afa107429a873d11da23ec48187271d763a0c1af8e368bbb17746c38ee108aa3b0a2eec5dd1afe117c75f45dd88a211ac6c142578e7e1cf4a99405384e21cfc39e828d052e014c12b85dd0cae55cc37085770e7a15f429687348dc34ca437093db09e213cc22c8ead1cde1f1471346e18dc2114c7128e6b1d560d7c7458e6b07861cfc1dc873d23560bec4518ece8dc353a47568e8f1cde389c75f92e30c0645fc43d86530e7e1b843698ef324be3bb232bc25700a61fa432b47c59dde1f1470447e9851a0a5c2ee85770afa01843f4852f25c20f0c1dc82fb0aee15f42978e511c7e390c7308e191c76396c1b0850f10d70b7c61c47e98bba095c0298297051a09c471f8e431cc2386471d84650dc6188c9718e4922fe13c443d8e5d0c02194a39dc3811a29177602e873b0bba148c43592e11885177602982570bba11bc2328ec28bbb0a3414b873b14ba)) (q (ReplayFast.packedGroup 6 0x600081df1cb20d5e20e80530e821cfc21486170ac60d442fe86cb0c3e18fc6e78e9d1cfa09ee13b8ee283bf10743a0873f1d963b3c30b863f0bf9000608d80530da2000476584290c2e001c6de83511d160adc7358277023e0b7c3ff40018c421b4408d80530c0609ec328887d238e4b540ef8829000218749f085dc83bf014c2c085770ade15f40ef40018236188436886030ca221f48e392d500a64ac40008e590852185c1a88db50af236c213dc0330236014c994827b254a47142428e19198638ec1b48e6084f7014c72c84291b59024e02a841d0236014c3a083c30e7e0ee47818ec70852185c6e483510bfa3a542428e750c7e3c1c17d82df18a1015602a80931caa392402991c509061b5c0198677083a046c02987410e7e15bc2be83570c7e17f430d827b1d020dac1df8e7086d73a04030856f0afa4bd46fe850326a909ee030862706d609dc13d8ea11d0e1114748849f83da0262222c4452a250dae2418bac86af39f474e86f104ee2eea049c0550236014c6c58d931afe1b5c241809326ea21fc42283571ae635dc76f84951ac90d5e17a8d771aca046425c40939b16189c3118d731b3601b48ef4055812635dc0498d7f09061b3434c867700a60f0c1dc80550de231845dd82fb27aa24b2049c6cd0d3219dc08d805300660d5c24f86f106d617fc03086cd0d3210741e183b1077215bc25e809305fe379c6ce825b1cd5024e09180a324ae024c00f8163081d12f633b83c307620b546de8487057a303a222d1c70889127e36686990cee046c74586f106d5111643e937486af1b3433b8ec709060d5a1dfc4fb09aa34b21abc69902361bc468d428b80ba153202ac2d705be36746b9401b8006393200ad23b284d001e3a0963a80070a2c00380530e821cfc30080030c2218d400d85fd002a4e94124805107860ec416a80550906242202ac0150ade3a6422282f51cf209d46c781232a7e463c92b40518e821eb2001c28b00a6000c241848500a23c0c2148dc880a318041458003090a1782001c11b0006158c0288f031d2a1b7468d40518006158c300828b0876046c029835705ea12f496a882b105e4884422862f249612e436b8e78800718040298055000610a46e483bf097a3682001c0550d96180414580070236014c2f18f031d2a37240018ded05ea39d413a8d8b02463e62001c60700a2046425c92b310862104001849f238e48843d894c901d2177c18286868bc7180402a85e1887616042bb8499097b001c02982f5097a00e42f18e65050617846b945e38072001c029827d04ee35dc2f0c05b0246025a25ecdb504ee36c21dfc43b0b0215dc75440558d961804145843b0236014c2c08577077e015425e8f031cea181c4168488897b0a2c08d8624877f0a2c36585e10056180408d80530c2e1ba43128e951e1a047c1df8ded05ea39d21dfc28b000e046c029856f0e7a15f413a82731b163acc04e83bf0bc63c242818e0f0856136c4178d2f108a1db425e46258c4a180c711462f823e38fa2f0c05102263b4a2b1c7412bb50a2e21d874105163b1c30885630c5e3b2a2b1c601088a19dc1458ec70c22014c3a083c30e7e0ec431a85fd002a091c16a805305163b1c308873f0e8218d42fe80150492091c17a8e6b0036001c1e1856f1d1609d46bf81232c0a463c4cb444588760d5e2c0926e8517001c08d862506ae379c145883b11023a2c08d828105061b8c7558d7f013a539432843578c4a001c08d80531d160a0414182770dc63aac6bf8e6b0066016c04e91df29ca3b6c328887b244210fc43085070a16389476181e3114a4e3a145c0512629001e0038e4880ab0bd424c400780a61784003828b00a9077e77c84290ac5015602a8145000e55bc08d8053175e135c26d8efc800f015408d8053000e077c1ab84450c3a136c5d7444580a612145db84db1e2618049a28f0886af015400381df02363bd493d83570c39077e39f8444800f01540a2811b0ade15f4281864b0aee1cfc2c0874100a6046c21d861b03be014c39e80070ca72f0c12ecbcf0e4e2e7a0efc54f11aa2eb45d885fd09522ecc3588496800f186c08d80530e82194c214868d0d2a1b2c15b81df1bae3a9408f800683bf1cfc39e92eb04ba1cc474a8e750c7a077a329c73d1e064bac85e464b89a200b4301842d238e21f493d461d80a63c4c2148dd28bc7180c3048f088bc3120c5de44898056122202ac5e108761d042f1848300aa184430e862f8d1a1b9c4b0461d8c22046c02987410e7e3a6446a85fd0c7618d473c87ed1e210156242848300aa192c6e4875b1ac5015602985050c5e36a402a861c8c97014c317c4291cb1187676c8dc88c0310ec4b045e18bc2178e0298bbc8bc3014c24184850bbb38442148da489eb07249c844279796109a278c04b004a072c03f4443975e1c445c8428b8c360a2a213cbab0eda2e921dfc03d0d4d0a2e029873f27c255bc38c411b8516479c08d8e4d1ade1154724428b8516016c2bb811b0b021262145c053006602641d883bf0886109c1458cba8887046c724844f1c99109e08d91e7084e118c2278ee0884f3afc22b8ec28237046c8f38e48851713c497a81ed06b1046e2328e5501071844476405380a6020c147828b0236191ca95842708ca119c6c544279afe11cc7634357a37639b2145c0830516046c1a8823f0d36) (q (ReplayFast.packedGroup 6 0x40cc1b0902a885b09d495a402b805610b26cbc0a3006e0a526c9d1791b1f0ea410b4d8b863a4f14a5a4d878732418a3e0c04f25690cce7ec81171ea504d609a835d06661f040cf4d8387a20c946df4d7f8b1217223dfcfdf0f7e359a28ac4bf0b4a145235dc5bf08ee1aec24e4295852a45ea472c29511c92c1e14a8b069aef0a54a094d73852a393a6b7c29523c135ae14a905c9ad30a548c64889852a22226b2c2952b31358e14a94ac9a6f0a54ab24d1f852a4cd2661c2952aad1afe14a86be8d7b0a5435e4cbb852a3f72634c29528451aae14a86aa98a30a54a8a4c43852a46525e5c29524e903f614a80fc97770a549c34bb7852a37ca5d7c2951b892eb614a945a97570a547934b93852a531a0bbc29502ed2e4614a91d496970a54a264b11852a3c3a545c295248527ae14a9252934b0a5492245fd852a17f200fc295003d1606019858093473b749cd49a189e647ca2b1c58d0b4e158a4b1c593265d258601a8434929b325464e84a71311251e08c80e8925b0de4ae0491b979e2c3c8b68b9e922b1a4c93b84fc921324245ed867d17bd2426342867f1935240e1c09482920358c440f48fd8b36414247dc63300ae372a47ac03100ba076c04a47318bd21cc2478c93f0a52126a46ac3ed079e163c10687cf1622540a452c3870da113ee261854f09f508260a8820891470a5416a80a323c901060208e3d27664e5a44fc29501924ab244bd01b1e8a06fc7fd435193e22e5c1c38ba8869f0d441a7410f852a043c01048939a7e1dd467d48919122121c2418fbc91233f142429134911f423c26d90ba90ff251c43f8f4d04ea416a43fc28304ee3d0243cc38506320e6a438c323073521ae18e958c90c30ccc3e146d987de169c2c686d890ab163c6e39205091121369bb886490870f2c1c3840a90830f44941482fa3ae4a0c17092028a9b16f42a6482d8b3e5262415c5b50ebd1e5e3c0928a89130f3c24443bf81ba0efa20dcfeb2be644221dfc94d2a810a5620d8915077e0a522eec0fb05f9158e3cb874c8837106c47a85630bba0a522b1c6b50ac51a360fd83a68bf34cdc6d3454d81ee15321dfc76d0ac60efc48d45f5815e04aa2f7c48509063e9a2b1c5630bf20a5436d86e520d9158e2fa85ef11fa19842b145f98bf217bc34647ff87da4eb23f6c0dd015e04a23dbc3eb08191eb61ec82bd04191b8607b91868db30f4490346d19b4e45c4a7046c99a6e207a328c3e30ca11a9e4d284a913451a1eab0815127f5195e3bd951a8c4b0ffc312441fa40a102a20ec0050ec90efe20e841f0b7e0efa328c0cd2349193eae2884d09c1192e2128ffc8c5f039480046258d6e0bfa311c4012975187e1b4911c8c3b11547a6461b87ae467c73b4601a32239da2ffd1a10415178e1e8951e8bc321948ba8e768bbf169ca6c45dd8ede246a2c0c29b049115f62d8852c8af322443db80e88aef41dc20290648adf1ad439945618ad2103a2a6c3fd22f1106e2d989a0852b24042fa85ef0ac6199c48085630ac210742a686cb0dd61bb414a8467089e0a6c7a4429584e2158c20e841b21124194848908f08b618ac3368f47052a415402b82df25e24ad22b1c41d0836158c84484592119158e22784652135158620e841b212e113c852454d8bea17bc33044d7846608d440144d3862a482a25ec4d3102d12e63e8884909bd12261f7840a888b121c847442f87ba10ae3e7917508534c7c6b343c5890a120c1b543bf8d6a125a1b5d5011c150d5e7ab8fce86a7136c217435182a6053c545434f97262a140a889ea85eb017c9794045808a045c239807c80470124011923b04b509ee1ed867f0b1a1d3212dc6070911020e04190a708b242620efcb6b0a762d9a08dc11b203e143c851411b8a1a142c81340e581ca3ff426a900681cb136426b90928127429c834828120f5020e2378457213501562ce85d080a7212c2e4401b8cde1b243464015979235643278d26800f0f748d18e0a80070b7c6344001a3ce006c000805323890006001801b0106000408d80070dae17fc00a8e8b1cd6096c0248de71126125476740158006046c000801b0106001c36b8353238e21f42b08e3a800f3b1c74a8e75004e181c2418121002a10aa001c01b0106000408d80071d963c0c0138603000639e474c805184fa189c09086e30789000e003873f0e82006c20e80511e2218fc2fe861b1e260004765802701063c0c08d805305ea000c74c8def02421b8c022807d0f461e9c8e388811ce639b475e8ef91c220d3c0f5839680a3001c00d80831e06000402983c307721a6436880511cf236740018e990de20bfc09080fb12c501460038ecb0036020c78186030002046c02488931d31001e028801b01061074000811b00a61cfc21486170ac6001ca2d83510c7e01542428dc91b9e36d46d8860301c9015600d861706a2020c000811b1d8e077c7458e6b009221e2028c11b00a62eb4001c0030036020c0008e951d3209f430b83511cc9000e00d8083083a000439f828304ea3c0c73a8563000e191ca2d40018006000430880831d7e0144774848312c21d0439f8635121217f2028c00301063afc308811b00a61d0439f873d0852158c0288dc10dda3bb42428ef3121217f431b8d1f1de100060018e4d00a6015404980011b1e35fc21486170ac60d5c6b183511aee1b2c310827b1ae5) (ReplayFast.packedGroup 6 0x12601186d7216d00ae0f18dc08047012403e80231ea6479c84a861100664ec4851802b215e01fc804809f03da027404c8667218a016c31a8e6d1fb24ae4860409f80463d4c01590af277a409c024826b20be42141af8cc680ff008c7a9802b215e4ef4813804900fa09ac82f93d1210a0d7c5cd827320e500ae0118f5300fa4ec48518e39009209ac82f91e7212a14dc04f900927a24f8403f90c50a0e14c430484d52492017409b828b106e2d2c8e3802a813f008c7a9807d2762428c024826b20be479c84a924b106e471c9998483090a42f4a108fac805700ac7d6407fa10a09ac82f80231ea601f49d890a30c6601248f3909527c2431426a84f511f2409a024c04900fb008c14d8f528093479c84a8611275e113c8514023a3ce4254233826b20be027c03e908523ce4254135905f00460ccc804829900fe01244d1860703890cce03e93d1210907169a290bc80ff09ac82f807f013f09d4839407fa182008c03e908504d6417c02493d120124c4c3d0917f0f51008e04f902700fa4214135905f0092479c84a802727a20a6480481bf20e609d403f87a30f42471c8bf8e6d085a431486093b7268a3eb401190bc813f01f4842826b20be027c308829920e610b486086350ccd027e8579297214609ac972905e80fb09ac82f804923ce4254013827912be01f43f587a710763c0403f90af038a409c94b8e0680fb09ac82f91e7212a009c41e8fd900fa409c729907280fb09ac82f804904f2479c84a8027107a01bc27890a3066601f43d087b11fb24a5c03590af013e40244d185db10e641ca04fc26b20be00f409b801f013e41cc16e8946907b13c4851826b20be125486087a9885a41ca278c26b20be09e402491e7212a009c42f8e7b204e0b5c46d883d0f5213c403f807d201206f4086803d026e3a145e58b9c9d0b01bc19948db84d6236a703d24b2145257e8f38467212909ae147826a89e31154278426b84d601948fa426ba74e3a1470390851ea641cc13f826b12be04b44908ee703dd3a167a9812120e5381e9d38f5323f6409c02391e7212a119c4af826b201200b431d807b0f46471c736929f2189257e9d38f5304d640240e581bf210a47ec813426ba7a2479c84a9085274e3d4c135833308ce3a14096895e84d74e9c7a9908504d641cc74291e7212a119c0908e069d0f1b8c8394e8584fe41ca741c28320e5127e1388281093d236e925905e893f127c842488380764cf2310d3731dd507363698621024211cc46d88830caa428c0238881204e1e9c6cb8081201206f40e6933f0a4642ba3e0c271051a0b4c839905f25421f047ec4d8f8452089c2b48d8e9d03004c00781b69cfb00cc9e143af84062d2c1d74e73879e481a6fec3d10fb645bc8ba881d2bde1b7420641c3879e207440f916f0f9e45740e1820a85cf0fc417345158a721452452c3cb114908262ca820886a700b41a94dcf861639ca216c04908590a2e018828a984316f46e744fb87fe37f217ac59d09f50a4614882f487870ed41e145818c22160213dc77704f50e761e98c2084a308c41284373904a0dca1adc39d06b5131628384c498d34c84ada4b078b7231a2173c30d05cd23961f088e4877b1aac583400b877a002a73cc3b32a110a4e3b782929ceb0f74a4442bf873a0afa739c3db29f137ae3b78dea97770cdc91843c387862eea738c5bb1b961d8a737c3ed10d5107e20f85c89cd70ea46c447d58faa3fd416e90e29ccf0ffc1e34e65ac5a207a714ce2929c1398673f82e128fd397619695fa877f0efcaa08fd705be3f3272dc59920a139661f695e323350d1e1bc832d068d044e1e783ed0b521034089936c9cab0f3ca074e5181be3812727c1e5072d39361e78599041539261ee877b06fe102a6dbc53f1b6d387e3858e1e9c87167421b84fa9c770f1484b4e378ef24da271ac4bf0c9d38c607c92809bb30fa46ec8fe69c5f1dfc6b84e2d8b6a5282714c81d22de22d471043a18cee57ba0d0ce1307420682713c32d0341195e2c686569c4b55d42054e23879e55a4ab14e219cfe56aca3f4e1f828a45da6cec5a70eb1366e70f8d9d1b3640ba6cec3691b3a432270fd0ef1b3a40ca3eac69908360b8416f8fe488131f54a0342c5915e22cc3fa879d058a0e8c2044e1b831e498270cc32d237d38561f7876f1c2739dc8c888429c23384422d846720253846799844f1e6136664018d989c1f0f54ae84e09863a3e6a702cfa5073538063978db49bfb1adc3b34dfb80c601ac99340d3802e003c0694df79bf608826edc017001e376a6f9c599016e414266bc3eb060e584245ec3ed0626519c66b47e187fa4a9a088c3ed079e22e445e88bf0f9e1f843ce820d1cfe04442064ce787de0fac67386e1187937c60c98541059137be07c93469bdb0ff407b82269bd3162c1f6877b1bcf1a146df4de387fa36b26edc5b71a3e03c41144dd78c1a47226e9c5410b912ede8bc954b176d35fe2d28d7e9b9f132c0d6852e9b971cbc39685fc9b9315046db4dc58b1e371a6e0d3430026487a6dfc3d1288610326dec775108536963ba8da48af315e435147cb879e17fc24441d983b21f2c2054db9a2de45726dac5bb0ebd36c61f783cb0b361dbcae84dad8b6e4a9c14a822a9b531f3c8ba8fdf23321d2a6d2c3ef03a536862cf947c8c9f16540ac864e9b3b0d8c1af90cc9b37)))) (q (q (ReplayFast.packedGroup 6 0x58346d744198f9a229c214426984d2234a20bc091025109a613483dd04d2243c2c785a9082e10640fd88f3100e22c47058269121e163c2d48417083207ec2b387d7041a121c483491997362462729c537296d2e6e48785a711e609a42c78419082e07ec40388b117361f5c1ee8d67263e241a479c90f0ef623ca5cdc269121e163c0fd8419082e169c2b349a3898657c2489c3cf033616b46fb490d899250aa1b7c3eb134509a6134836f122523fe053801e8ec716fc3b1421987c6033410c422f8b7a2e4c11748d19cca210a1b7c36f11a123862258ba2919708541d494ba86df0dbc46588ff120e24348ec94a9015e23cc2c6877b17361a1447048ff91fe0dba722ce6b042923fe2a288fe907b0de441e4e1f814607c4a85802f003d36660b8872928f2227c0d5808503e1232e465854b11fd104e2de84c30b4207fc11491791b262e4c1dc930c86df0dbc209890e91830f8ca0e44138b1a1db42d384130832105c9c491e71c890dbe48c890f11820dbc47948c19b32234cb0688c09b33366448747638ec61d9c35a87869153482418388a89bc7132c0d6816926b10dbe2d4858d06dd2e6e2098417173657ba6d7c90f1182366625589069b1f291c6c74b9d89ba48b47314a4781e203ac00f436f8ef60dba113c3fd01fa089a1b7c419082e07f49c4435b86b60dba4d8c58d0ef61722299c061136214ca48bc7750815243e489826984d223ca477d1750f9e3f7c70f918484d309a448348e98a1e3792428cb93230110562cd8b9c84d3366448b841504d251023f1c77f0b6a1ad49448daf0b9e176432194a4882b10542ce82692429105620a890c8b230f8c8b280c7081e033c6f1441591d216443f18851123239f4b0a841491d3214472c87e304d24af2428c7e3121a39f447f88ef2c2a243a3f1c91910a2243447487e2921f14ec48748ef91fe152446548e98b3e23fc2a4853b1196506c48747e384d2175c3b488d311a207ec2c883ef04d2106420b85af102e1f8c5238e530f9a063c465837726563932428c26908264f6c845426984d2246447488d110a239ec6b885991cda234c1f6890f0b5a1f8c0cd88ee9cfb23fc25388c09cf736643bf89169cdb09a448c854f0aa614dc72c88e98ac221466cc89168a27063c6f74415921a243c2d587510826106420a84170e6a23bc393851310a2211c40284df03f63b5c0a288d127ba4a6a134c8e904d2153c48788ef19231d446484e138e6a008a474c7510aa61cd4011890f0e4e23ba25cc4350866003c4d842698ede0fbc29b8597121a104c20c84b911962344709859f11d23cac0a288ef09be09a42f14e5989722342729c1fd0832105c2cb94971ff1392e33e87790b2e36fa703c1631a6d37060a981d89b33129447f4d9586520672690c7810bad16562cf83e322ca365c20744b9921a232c20984190b2a054425c956299231cd43938022973b1dbc1f783d10f96387c7124b9b915e20fc2454a478832105c40b87cd1bbe23423f1c1fd0832105c2b387e3044128762cf85d0938f0ca42cb867d1b7d268e189819c84a71dbc287825292bf19f470549478b7e546246dd5930ef6564c3b68d1691030fbc15183cd1b3121f68948f9304f2438243dc5a11722140a439d28506a1217e8b788b51cc1134e3bc84d2907b0f44938951a907720ec1be8381191920ee5118379148520de69285451a89135603388b6886310c426a482982c6227a3f5d5f71955061601b91e303090aee1d182bb05721f06a38820c8f533da413c90ce8a17143c28590368f4f0abc05647a39c7207e23c8c32d28c90c0e1d983028eb709cc7ac465987fe46d232ad037207a142c81c46279ff618863108627138e05645234627829e054c56e4621956e28740a88c908c0f048ca9f4603851a39f22f7c6cd0dae44022edc21104260ea42b4822a8ac3167c95f45058b3a156a27ac0051ae113c6906917122b513ae1e58e5889ab17bc7cf449f817e528c70144458cfa001a218c5ef08890cce8ad819128e90a4634c943084ef14e4903426b8b3a16dc2aa85d084b716343bd8dbe839b00f428041c589d610c48b0411ba0ea3d5413a9060813f0f44481409d84c257fa03fc6f50cde1bda028c2411aed0126098804d0f11009e02680a10f21008e01190b723ce42542328026808b1584115402780923d4c01380231d0642da013c023216e009c7438658804f01fc85191e7212a01247a98027004642dc30188810f4e02747d680451fb21254860907300a2073482f409d804642dc8f38d95212901fe8f3909500923d4c011875b216d012604f8bb504e201fc024905f00be008c85b91e7006641cc140849f210a42bc04e93ab0522046c28080e50a62348204fc049051a417a03fc04920be0a3402491c520bd01f60188505003e04ec2974049804642dc024827720e5012683980492146008c85b91e7212a180c3104049a0e6008c85b862723ce425404f8fd9092a0124860807f0da601f204fd1e7212a008c76f90b68093012485e9073004642dc31391e7212a125486086d3261621ec8bf87c100fb3b8c7d640498066008c85b862723ce425430180490caa21f443d91c722fe096c7d6807d214601fc14b9073210a392c9718fd9204e048c6cb921f201220a4857407f804642dc8f390952152048c8398edf1fb101f68f39095004642dc31386032732) (ReplayFast.packedGroup 6 0x3b52839c3eb20e542ee1f58b73062a096e33e825aa16f0c545b950afa4122f92315c3df274618aa851d20d197d23c620080f911e107368f381cc91e31ad44788946a12b0c1c4b95091860e2812204c2a3081142161e6951ea0e70c1c342825aa0bf0ddc3154fe1861a3f8282ec3eb060e563282dc3cf2b8140f65f18efaa06f03e46c48def07520ed40d681af113e51ec1089033972600c409348a987a222a2817c12b025e03d404c502b969604aa209c5a10b7a104c0648d9297c716f46f18be30192030c5238b9304512f8e2de8de317c6363c5c98a47015910261ec81fb065a10225f1c3e102f6084223dc47b18960c845e8447b862e0c245ff40ada2f20ed40568d92856711ec1594bd5a7822f8a4b8c32912e20c745ea5027a39609bc358849aa0270f5c9435009853e401e01980949f9b2194315d1750c551f7e21889ae8f531ea487890d904ea3dd23d4c7a904fe3f32315d4290fbd147e141827521c1111e3b68a7288371f5420d442d8c56111c28f842ca0031bd4379849b0c16112433344c9899214c27fac65f0bf91dde3bb8a6e9fd70f543434fe78eda34aa7f2c44b264d27ae1dd814313d519ae2f6866a8e67497406344c989921cca27ec4c309fa3f9404a44fd806a00c427e4fe580ba0184a124fdd9e260a7a7b0c61126ad245648a84fe90fb16e411581ad17951d6eae582d486b71d6c7b0427d90fa0d6c7ba827d21b13cb652d8a21235e27320dcc1b91e5a3d140e78f4a9fb317a49c0462f8fb645bc3e7917510c6521226dc62f215a136c8454fd7a39649942984fcf8a464c9a7e6c2731eb53f163bd8fc48ee31dec3b846c18d8238027e2c7771a291dc668b87711a293eb63e4956a9f4f16eca4f4f9b8d725202786cf0d1af93da66e58db49eb31ad40028e011b6a1cb412183bc9eaf12ac52a4b8b86520c4c1918b8a9ea717146dd4f3387de0fa45a44f278b8a541a78ccb93290d3c5e1f483eb187d3c56570854515e51ede18987b69e2718443304f11ac66267a787ccfb016e2b62786c525252525ee4bd90629e17197c378461d891a1472230c4611e16114c30e4f0ba13611b47a44461a11242342308f469c330ea49ca49878406563a4a0c035007e07c2497c3791c31060e0c18941125e053c4c34e678e7a0aa47334f0987c6103a783c339290d3beeb03883b9df620ec65f4f039d822d9a780c32917993bfe194831318ed3bf62d48b608ddf1ad49448e010e5a2eb41de865f0ddd12d61ca9082896312d42584efb907628cc1c38c829df330fc1c08a149def32343888d029deb12d42558cf89de70fbc431886d2b621e7448b49278bc60de44934ee79dce3a9a778c56b27693bbe2f189929ddb262473b89b29dd726cc38889889dd3157c8584ee7a8764a326dec3ef1b790d6e1ad887c9dcb0fbc1fc9294944b3b7451a837914493b8e5e584cb1dc3124c5d14edd87020e1c64240ad8ada02b276dc4c90e113b662af94b69d7f124c29a492d879624b2757c1ab1d7d031e0638eae9d8f16247634ed799e639dc6434ed593ce210c59c4ed3895634fa767c5e3187d3b2e2c4858b16b53b1e2c58d2e9d8b12ac5b04ec38e222d6a760c71116713afe0d2801e9c4f0df4713439f9bc655246618bcb035e2e4c4f5839e9d7b52ec1d994bd035203fc69b8e07290d3aeea5d83b303524b9c6614eb98032003c0c44eb78a8e351a75ad6431aa13ace73e8a648f830f3c3e04e5186263942757c0cf003d3ab60cf8eaba5220032754c15303a935566aa941119b13a962cd876f02223792750c77f0d6a4a2c37a95d709aa17622bac6af17590d0e1e8834329c1089e154873d07fe1adc1e391b5128e03f638295a6808b0ff415483e31d0e011411380fd1a3e15d48bc40458346058c0224e91975e1ae40838e9129013a761ea820c9d3317b499c4e91813a2eba747c9b51a66129c6924e8b8aaa0152744c59f1d0e0f8c5d7840f002e381a743c3e32c153a168d38e769d07031c2b58d371a3e050a605cca70e223512446c3ff08391fe68e092088fbf1f3c760435b850a56b210ec67d0cfe302a0dbc35b043a1c8c3ef916f10561fe440e8699036d0d6e1f68381032208743ef87dd22de1fe4407881d06b50cce1f683328d0716bc1f689c70b2e0f446df9123081a1a0c33c881d116a5164a3f862910331be4351c6a3111a206273ec387194d22661f783e919b92166389889910b139ee0a1801e8b23167c2c84e6d8ede355a134c7791aa501261348048804f09a401347bf84d21efa128c26904a10036134800c8f1309a43c4481984d2206242dc26910b5179e13485e690b309a442c486f84d221ba3cac2690f291e36134878c9cd70e0466d4e658ede4f02731c3ed07d62cb272cc4d522ad23561f9819102a24fd23c7d3dd0f1e4a6a1cfc4792ab506de1cf82ea8207040c0db4737a6f21cda08fc3812691044e46a811f02252e6e5cd8d509bab30746d7c6a51a652e6e5cd89b49ac3093c86c4b9b895634ca16cc7db0fba200c40782d892331a1424f490f8ab242c2483c3ef062a45a476248f3903e178a469c04d01c21f3c8ba88d285c30b5c35a928921860b8416f8fdb1ac24182469c26907ba166c7ef820d22b204c401493be86cf0fec0fe916f116a0d9c3e148078b361f3445387ad1c15159e2cc83fb1cb637544664429913e5822134c91904d2)) (q (ReplayFast.packedGroup 6 0x25ae2e287831d66329c1f785a70b160f2c93f869912d623423d9cca71b622be226fc9691c0624f2215c42b0f6612ac4dd447f88fe137a3d9c42b0f653bee2438f1e8f6712ac0bf8e8f0a823a3c2c585a70b92218c45a8ddd13251e363c687b28207566c0814ed98952342242cc85915f13ade11488f902490cd619a8cbe9d531ac437a4e7981ee56746f6442b9a2e17140bf842b2c42162c68594c30b9221948ba8863116a3774857890fac321e0c48748599c063072392c72510b12a7675b8a9c96db37745a3442b95b205fc68b85a708552a7666e940b16d923ce8b784188857162cb10842b0b91201e1fb8df085770fbc35983d129fa0d9c15d8e0a8d672074403958c82ff05fc52a817f11e62a74359498f8b1a38da426c98f063a2fa2359c6b3109a05fc1e88b61199a16a41f6811e909b05fc67d41c3879e163c2d483ed0386172420f884d05912a763b488930b76527c8bc8cfa946f0f341e78a9c93f70df475446819252458449942918f9a169c148432b8d020c7c195472f87d2271a359d1cf11e505fe47991cf02fd0e8e32f869486570f34b0883a31fcd05fe0bf89e702fe0cac89a436da3fe0db417e432b82fe0cac255893486571acc47983ff02fe0cac25189fb0d0a28dc1f68f05083a20ea195c8f3021a16ec27d872f0d6e0ffc15493f7046e0e5419546b38d6605fc2234c35abde2902359c6b302fe44d258aca071c06273a359c6b305d92c2649b93c114111ace0bf8a73186a05fc251900113f51946359959e82ff0bb447985c502fe1da43288fa71ab519460bf85c511b505fe0bf854b89462d621d0cce5063e2c520bfc17f0952339468a85a9241a45bc8b442658b52218c8b790a282ff152c81e88f302fe16ec1ff84fb0e5a1cbc77d841d07da16a41e88265023e1a145f9417f8b5205fc8608b0882ff23cc81e854b0b8a1e0c2d4858b02fe17241d09201260d0e862d483d11076099493f86772b0509961f6883b1e0905fe2e283ed0b52162c431886d22de22d43ce920d22ba51fc7108843031e1a641d08c831db2254c4a4889f04c209941cb8e7902fd0e86432917507421942774d20917c1152e2d4903d11e63ba42dd84fb0e5a1cbc2a5886310ca45bc8ba920d215e3bee5d686508a9716a42c585c90a9633c2774cee920793b6645a8de50e4651fc34c916f2b66063c73f80dd1db13ba62e287830b8a3bec90096591dd146469048a9683870f3c8c881c329c21f340e48db8a323457c1e781c3039e53828b0c3e9275940f681e9160a2f70e5caa89086a07b1714479903d0ed23e9c46d506f90ca1f3c837503da2f623cc07d85b928c61ff6095812d08f240f2195c8f305520adc36582d70ea216ec1ff86b709f6189417d872f27b209c411b883b20c6420419592ab0ff945ee4799453200323cc2e287831df608dc800515b805e0262877c3ed1c451c861a883890e413e6e07d8f9aa00303ec35c9000a19b3a347018be09613162c58485c888330f7420c4c859d1a3212861c6a50952309a855c12b025a40f601780d89fcf380c05f945c858f0f6c3428e03017e1f4c3fa82c696d3128c7f343f987f22da261ac58b07b6482434291750ac6394c61a4efd8946301a6b0d26d0421333e3528942985b482458f4aaf985a1fec5574c3596b2152c4f34a5fa1560492525ca4b084a297a443d307110d23ce870877b186a43844798d60986b333c61a85c50f0640f41764ccfa1c223cc6678d61a2f6456c2c68d611df92d5e5af84af16ad3bf68b883d11dfa107a667d60d219a1a9a61ad0e10ef630d2426c1c1109930d666790e111e630d4877915b07a216345b08d3f18c634742a5882e999f456c87088f322e2456c2c690e111e630d48778aeb1c1e430c8289191103603e4667519190aa35862a58d1c999f02bc2e2878321de327c7828677199e08dc37b8e390251333e6678c6528720e5c6b08bbe986b456c86190e111e60f442c690cd186a2bac8b8840b1c1e46442d481c3083d464635a8b351e0a00144b550c391e645fa216c76b2bd1012e025842c90373b4c40d4f33840657b24e3c779138d245e1f78916920f1dcc483491387e6244a214c0130851381e0b78e068387163c0e141a1870e06826c1c7791b0500b601692e892e31de4861447b88f604344b8473387c61cca785c68b1e1535fe29c8d7e9923141c64848558eea21526adcfc5258d1dc63b88d5a8c130fb4799460780b6181a1a9c60906a5463614d93b086e70f341b942c5879a0b12712c3cf1c4937de1f68df69c930f74a484e478ef2391a3b6c3e91c91158e3b685628db31dec36c434f837a0d3a8bfcd1d095e34f261ac3eb07d230d28bdc3eb07da2caa8bcc77d1a7945c61c08ccca2b72954479d0e10ef6128c870915b11e62d6444d85a907a2047c6635169903a178a479d15b094643842e29161219a1e0c176903d15c223cc66351618952128c6944ce787d2339a8adc4a3149144d62548a6e91e710bc47951098b1a44061e8841ea1e30c34a2750ef87d60fbc63250e38b1e0f3c20f505b8702416a729c5a911721f6c4328de528fe56cc73f85c90e461a640c780dd1ca5438667d84a319e14366255899ea19f10bc45c50cd91e20bb2215c3dd08562192864cd15218b12a467d50c38cfa57ba76aced5161d4306431916f241a33a2443c88714913b56436879d046e) (q (ReplayFast.packedGroup 6 0x218c8b78da703fe10ac1138b30823f040c0e0817f0b8a047c20e8787239a0b2c60e441d82fe0704081811f183a2dac165868507da0ffc782841d1d65047e74794531cc62dac1e885a9023e336a16dc47b13010b2e8398c6c84ab178c5f94209a4e63bba0a3c3e3019a0b2a02cc059020607042c5817f0412095457c85a50a821724432886d22ea1e7413291cf028d099682e8aa484ab08242008dd51b9221943e7858b2186107486642098b16082457c85a50a821724431886522de45d46d382da8413070c104906f1b9108260e186a51639072e66b8b20828f4824549405982fe070408180590b16051c2d285410b9221b43ce81cb0bc612a42e28787239a30f47f082371799072e2c585a50a821724432886d0f3a218c8b78da70f9e12a412a91d3155e0fac4218cae828f07040bf81031d1e0164a2981cb028e32920e5c58b103e45d44b8842f15ed051e2698d5280b309942c585a50a821724431916f1b4e016427a8005046e45ea02cc58b0b4a15042e4886322de369c43287cf00b2474c0e540598b1616942a085c910da1e7402c8ab107d6210c55f40598b1616942a085c910ca45d4af78679108e1f3c43181fb0412457c4668e8d017a02cc0a38481100a130461785a50a82172443291752bde195c302886d0f3a178c42583d107d61a3402c42659d1e514c2a384f5000a099417090748a8f162c73e8c6d07d63c14243905115f110ae2d285410b92218c8b78da710da1e741f58fe11da9099659681c31555040e2558103038205fc2a3810302fe09942a0858b0b4a172443291750b1610aa132cb4f17f616a413292088e270bbc1d345478a8e162c2d285410b9221948ba960d1af1151eb0689b4885742bc904940b162d0996458884b04c90b6e9048a7484cb162cb1085c882070b6c081899f07be07040bf80cd04ca0b2e94991871d022a2c108426582fe03344a982cb038210ac76c858b0b4a17241328b548857162c2a387fb0e25040e16d81c10b1605fc0818e8f131624f42a0940b1b92253c432840122ea10744af899c8207070421584010e7a05fc3d482a901ee040c49f47a988560704a8e817f2c4222542c585c50f0e35f406d95a926c218f42fe80f90dfe1c1449f8d0b0b4a1724432823707be0e5c400835911f21ea244ac1c109ea10aa400c62b151110ae0e0817f28a610aa3fdc73d07fe0aa41ef8625286a03b41d787b3848235aa389c71328162d52215c58b0a8e16942a0842b0b9218ac43245478b1632e45a7962128150e9ead492c085b707042c5817f05b60f8c23f85a50a82172443387c9074e262c4c28195281627ec4a7899b0802170c5db43a78a8e514c1d347139862201c59d4547819a0f8c94996191d02358223fc4a319d90b6e16d8d0a88572aa44038a78874f162c5aa8807189908260fd84bf0412054423f42db8b1616942a085c910ca1f3c64687fb15b1095653e8e8d166d072e53f8e8d1671070625581c10f6610ac2c5817f0396355c2d285410b92218c436916f0f3a369c12a91cf164642145a442558b4a15042e4886d0f3a4844146838104a90a365fa905d1881072e2c581cb051a26ec1f180cd05b616942a08df10b9221b43ce83a7087b552472f82110ad205a45238eb6874f178c5a442db819a254c1f18cdd1a8e2a741c085472a9208442f1814502d220847d68d8e83970a3476e81ca851b0f9c1f492110c12265415480f7019a39e417c828d0249072e2c581cb04ab16942a09100839726d465496190342351a0e0c4ab0f662c143d9842b02fe09546ab858b0b4a15042e488650f9e1ecc7018c2880b316942a085c910ca45d432b886d0f3a212c43183eb2416102c0e581c100b109562c582551aae16942a085c910c621b48b7880d0f3a369c16d83a7128a2a045598acd05520ff407b838107d2065417c95c1049a51b21d3c3cf0b9221941ef83a7235a48421d3c5c910da1e74432840b07160e0454342db8b4a15041e885c910da1e741f5840b070233a212acedd04aa16942a085c910ca1f3c16d83e9190a2b3216dc5c910da1e74421841f079e2b0212ac899122d0166389889510de20043c483a7087a095416d8058922f32a47078afa90e30e2c43847b3895610ac2c587b30a82371c432917512d648242c585411b4a233e3938bf290b30eec1d683588f6725ac3d9842b02fe26d442c83e107de169c2c585c5122e2074412916f116a212c3ac8dc70d32336c75a920d119e2daa48bc917183921666de881f0f9e21626decdbd122f0f3473589169b7b2fb482d8a9e994b30e482d8aaa92d71ecc21583ef0b4e162c0bf896b0a8232941e8841f046e256a652c541194a162c6e3886522ea03344a9858b07a21d3433b8d43a7b610c2652c58b0a82371c436879d1a860e2c6524d438b1615046e388651b4a1c9c1f785a7150f45d41e8874d083e19dc1bb82371e4a2a1a4b5c58b136a25ac2f18cda994b0fbca6a496b903e20944258dc712d610bc57c496b819a254c4b3490f8e16195a3d9c4ab0f65233e07c934724ba56123d9c42b0b1605fc3d985411b8e21b43ce8dbd131210ac2c5817f0f6615046e3886d0f3a36f443291751dd210ac0bf87b30a821714487896a8d1b08cc11a868d119d25ae2c585411b8e21b43ce8dbd10ca10bc55f47b387de162c4da87b312d612a465288d11c2a1a146a196191835) (ReplayFast.packedGroup 6 0x17e1e694050b3e165c342888107de1dbc9048dbf114e22cc18c916f116a1e74205805f10e620ea02fc0f31d4604b44e9805f1c4122067168a7290e70f847958169113e085a421ca55003629ac4218a15140e290c25e88478ede29ca421ca550ac2210a361c685060e0a8c3ed87f30d85210e50a8a43140e1a1424f89ce900b57141c2931a90030f343b790ca84132f8c10444bd8b2e12f23fdc30706f20cb4440416182c251623ecc37912251ea62cc88cc8f2f03e40954349869256f2397d06920d611a483241af90e6290a00dc01b035e290a28bc53b0a2d06be3bc8a6e8037006c52181af14d229443d488b30f3a134c6dd8a10835f06bc52a468182621efa25ec30707d6379a0d7ca43035e29bc1e8915911661e742698681142a50144ed83e92b824eb41bf89d9097a2752340c8b30f3a1ffc6c18a0711661e747fc883b0a9b08dc4f841af835e2952222c1ff07c6399a0d7ca6f035e0f448ac88b30f3a134c22286810f2e1534492872f14191e5e491872f13ed1a069e086808a9b0f448ac88b30f3a22c43cd867d0b2e16442a68dbf07d224a4a8789c28a9b0f441948325125224843cb95c0888b247c39789da835f0fb44e38934803706bc00d844514da291452b8a7107a24564459879d09a6285c2a683ed13d250142c88b088a9b165c4e38e37126e50b45044445888a290a240c0c722c911162228a6f035e006c52a83ef0b2e19f44e38e371b7e24a44988923062a20044928591123d111653781af0036111451f8a39285a19f42f58480888b29bc0d7801b088a2944a1689fd0bd619fc240c781217d11161e883ef0b2e19f48ac8e371b7e229c18a88b509021f642a684448fb30fbc2cb8e370fb250b44fb880113a91f664f18801145d1206508942d13e910561f7925528fe0f441a1840d0fb637d20d7c1af148a1de453841af8ed61dbc520401b94aa105400d8a6d148a274451a8a7107d2271c2cc867d126e36fca028315142d006e00d81af090219f42cb83ef138e25c471b8dbf123a24a44598923064a001c3ce89210f2f08dc49341af948224cc4e68a3107de4f046f98a05135a0de411b8a208037006c20a85970cfa1e5c4af81af114e22cc45a879d088a54942698a3c888b1f646ee8445145d1f665309405141d1e5e4e589c5280a0fbc6df8315138106be4af88b30f3a06bc5138a2f09a61116a028a0c835f290c4af88b30f3a06bc352848909a6111450182372a2d1116a028ef8835f06bc51f8a1b235e4a3c51d41af925a134c50f94051415006e20a8a4114d2273451883ef280a1a945098a050036298c3938ddd04ae49541868a21046e27ba00dc9cd0d4a281407c8def0036148c9938796803737bc0d781ad16964a3ca028e310036350a20aca55100a10542228a4513a224dc53886091b2911162228a31125256fc4e14445888a2004240c92b2b7e2712222ca411266273405b8566882b20140868481082a11143c087fa8903201442385970fb228c451a89c3144e19f41fd84808fb3210c53389d114e2466c3ec895e908f20142228597108628b451888c31386289c33e897106d6229c6f580bd22de56cc73f8199004d210e8b68a3d1002298a402c9e513ba27a44de867d07de16643528dbf000e275419289d9097b08dc4e94415882a28c451a89c3144e19f41fd859909031a946df89f7064a08dc4f6441587e6165c20a8a4513a229c4352867d141236fc192823713e5105608685af082a19f440088c5138a257c1ee836b114e10b405e916f2b6639fc0cb8026882b16bc2cb81fd148229a44e683d10d4a159ca7e874b140a30d42408237135a12243e58415103a12f452d47fb8ff6270c5178a19235e500451547fb900a1feca0088011476286c8d789c4900b29a451f88018b2e0f44a7e89708ff729044e68a211e5a0de420a47a994d228fc389c59712e1111652289d114e2182451284448a8310f402c847b8ef633ea165c2cb1d1910f602c85c502fe051c5cd8ccd0b1a040c436879d0bc633ea0a3c43d03821cf402c817f0a8234cc23d84010b86051c94991870dc2552c9908e811ad21c4c15a454180b205fc69987fb0a8245c467d45418a8216943d447fb80b2333221ec059087a05fc747883b19f632742a085a5199a0f2c1f4858d083d1ea667d83e921c62baa21ec43d2c1a0702346c19503262cfa21ec17f00b234cc5b0843d19f519e62c695ee8a8f212c4d8447b8b1a11ea260c47f1572054c572447f829e054464b447b8206218c8b78cfb1b4e2d8221ec8a5193907062c681c0883b417460843a5916a0e921b8cc91199907061b88059083a0702215c2af003d10760818863116a34fc1d2cddd19990dc602c8892838305fc02c8d32803b00dc00e405980b21dec0e08fc500b10b2e0a783a4838301643b481c11ae205fc23f8541059606d491c9020859706540c98b3a84ab03e46f795d709364c84795806b1ac5089e07c95d684130f8c066843c83832da402c411f87020dc2081c5a51ba5016608f8103038201642c5817f2c1a3a3c2a085a50b9221b43ce886522ea482412a411f8206070402c858b02fe583474785410b4a1724436879d23a60824767405980b2040c0e0858b02fe047c2d285410b92218c432916f22ea369cb30858b0a8216942e4886322de369c2e282270f0e473485d8b30844f0f8c2a085a50b92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x70452144298382111a148cf571269013e0278c2f05da583414842eb81f217046c48def0752068c0d3889f085202b469b4291809e0a44175804f05da17e407c96151bde068c0d385092c1e40ac44f8a85250e2b0455d89cb156917e617682eb009e163c1e783eb01f237bcb0781a3034e40ac28480af119a1f3c40f840d20ba0c345bc45099b120ed46f78da32896209a175c2eb2c1a0bb2175c04f0382288a148c7751961086e3e7917513d9013e02782ed043631b461f8c912c1a31e210dcbe302fe222431181a90436022c0ba853718f22ac40f7837710a9013e176960d009d051e1e683072af5013e2e288db009e0bb405e81470a8229ca03dc58f00f6121c6df4147809e0bb40a389d117c62304066954902d2363c5239343024d051e02782ed01f20f3c2c783eb025608dc0579439041a0a441df404f8b8a236c176804f028e463ca3c80c90186216a0a3c2ed028e013a12ac8231199086e4448175111206a404581f0828f03e46c496151bde0ecc1d481a7028e30a41e8821b153e2a5c4e5960f1505086e2d389070436306c5f885f9181d086e2d383eb204e0efc34c8d9d24fe22e41bb8de0828f0fac82e881d116a051c10d907315d9086e66b8d3e828f03e42e08d9d0d321ff424e404f85da013c5f19201028e1a645f18254828f15042c683eb028e280450489ff0a72480a0a3c54107d6417440e88b51b3a12f452b404f85da013c2a089c9097a26fa027c3d1021a03e40278147140d013e2e0858f03f60fac10d83070546335c82e8e55103a207c3fb87cf119a00a405889ef009e1a6424e817f0a82293c23a8a570db2095c2d28509102d013e17482eb0462013a4f7c1fb02661f0a4f6c7ad0cf127a68ba89e39dd232723c5c78b2661276e60b8545180d27664b989d7912a26ba4e9c97320e626ba4e8c775087a273a429c7271bba214c6c049cb861a0dfc17145f9a19e37721e9c58f1ce50b061e983f7058104f61f685f881b7080439e840101b635f48c3813d252527061e989c093870f0c17d49c18d0a02fcad0920880930fb402449ad8116079c73d433f87ae1c442c9833f097e14eca2f48d387da482c40e881f22de088c46982208e930fb42cd8e3685830a8c33f82c0867f1c44a1942c1a8de0cfc3a482c0932b26047bb498580ca126a0ddc013001e06ea177c3e5078d04f6177813c9303118c23784711ef11e563ca8d5092d704dc92348f991f237ba3c6c1bd12d51afe1da82ad1ce118f631e85fc864b1afc1928c71061a2f1a35fcc491a1e0c445d240e781f61afc17e404f809e1e3407349718c72126a4b5d4d31d6916662cc8e0e92a702f45b7494f877a1aac9a7493f8122464a444d4bd0e52291a42dcd1f0ad615a41158229076603c452388890285209e0458d1e904702bc2b2480591721f6c73045dd8d721772076c0ed29891fbe2a889a28f83536c24447a986320c1c5c447a19aba1cd4adc802286eb066c1ba919a8f2b150c69347938262055c013414b82963ab229ec53d29610b9623c822e817b0b9404580bc873b0f441bc839d13ad1bf6154893e8d3f0494155864d81ea007a172cd891bde0ed40d181a71a3e2d2ca2542e387de209a144c32d06f257ea143c0fb082d02f66f780f90346069c5a5812480f716643e04049879e2012006c30d079e16bc1f7840d1086207440f88230f5239348b788b50fde02cc05e95b3044651fc6f28131009a012434f869d05c60b943ca800d0f42200c1b386fd10b61e4c1c28289050e193403d493f9bda0ff407b81a3034e39e45a58416926f1fac8854933810a007a0b2c16502ea007a498c18f2a5124ae35e94949253372c4864325864a0c545c442ab8556512a493c233046a1f0a492c7271465248e6f780f91bf62486aeb92e1264d247e5a5891d806604ba20acdef01f2488c02e8414922f1dfc95f944111931ad494495d70bb21bd407a91f6912b1a1444a9208918b167c2db8d891bde03e41d48d93081e0324061813717264d0c91148c3aa8a482244ad219115d22061ee85ab08591f4e3e9909114811f4e18a830b13f110560d6902a86831bcc37a91f90bb1017e15182c6803729ac00d805f0682290c52a91db13ce105416b859711021dbc3e989351192230c4f847d38b5e1dbc1e886b905523c2c11b883b1ff238a440e881f04c622d48db9175077a51641d982f12a361c8c9c287d2882b1ae41548e2d285a03eca5382fd09360ea48e28a730ede273c8d6881f082a12221a0c34114a90b9e173881d07d60c3444a43418682290a327c7110c9d22661ee8da886830d0444c48c386461a0a452c63726c2199a44cc935094e29221a0ca6b00360d0402f47d38e161c221a0c3410fa522561bf84068fa727c43e9889386fe28ca3e9ca1513e20c34a1c8397289e28ca1a0d42d0fa60fbc1a0876f139e279c3cb80af1cb6105611b883a86830fbca1681fd0b2e0f443b78a15139e37ac421874b1c9a08dc511841524aa0d0440e947f0f8645bc1718e7e90870fbc3e687cf10be540a3e9ca730fa61dfc53947d38dde3a8202fca6b0036210c52a8a43140e017c7168a731cca24d202fca551486017c50340f3a3d247f437b405fa80a017c079876f0d4a26f440089c281e738b44e885991c0602fc3e987d7107e22cca758e2d0b661ae407d94630de6126c17e84750cee38ac24594011495) (ReplayFast.packedGroup 6 0x466c514920913ed204e4ef920913a917d62a0817f149e12a42fa41998b4a05fc0cc48078f7e2992402c6450a611ff622d91408fe709fc141907c88db11b484547d3863a2e0228fd54f0a3e57e488247bf8a0e1cd4011877d924a29ca356c651047e0be417f86ad134a1c5c65d454d962a2952215c42b2ab908fe11f83c284fb4e9413e420b87b2163c10544c9899214b213bc33d239e001212dcd63042106662e4937f09522952081c86522ea2dcc13d8b20800b1ff43bd800481c31ad424d40058ffa15040148889009e279c00280e114e616341e88deb10864804af789d114aa121c46640e187d6141cb21858d07a220bc5394005809e222401480e10a821ff41f581032402273c0028a548207279c283964310820c34183854d140d038601485a50a0e222402780e10a821ddc52183eb0206279c0cc89cd26fe19e20ccc1fd07d6169418a88410a7216341e884d31bfa096c40f923504421f3c26b86811391040e52183eb0eee480408181990b1a296c29c82c9033633920ccc3eb062a27bc29c825b1499040e1f585a51d9627944f0831507a209da070c0290b4a2224027877d02061f4c3bb87f307d60f44206881d103e20948b787cf22ea212c6bf80e103fa48d411080e30332201446387bf139920161f583d1081a20944258d7f103e1f3c2c68e3709ae1a044df40e181c227923f9c777138a27e43528a3882073f142c6880702051df62a087770fa61df41fb87f31026480440246c38d86466a409c5391081201652d898f13fd1fce52084a914711df63be89dd13aa27941f5898e8efb1df408192011d95040e409810310ca21b48ba879d24162d4c13d8b168efb2dcc3be8b548fab1ca40b894790186032444f8eaf010a07ba2a5c8990fb51076045893285c3365c0fb407ba44a52e202cc77b079e16a41f5905d0d66207c724916f0f9e241c8ae402980523a3c444841d0a9601643bd87d505c20fac57c807b046e0c345e147d59b860b8625e8c1c80b30164532400580f60014170454b8052342a20ec0291a65063620c885f00f500a6870877b0a96438444483f70052063420e87d51eb21fcc20c807b10be128c69547f389462b823eac4bd1df913fe2518a9a883b05fc402817f0e521fcc25589d2831b152c870888907ee05fc01489cb07a206342a8841d09fe3d643ea44ff903a10341868237177910760bf818d0aa222241fb85a9083a45bc111915d01ba063c27f87d5934634fa27fc1790aa2130c2dd84fe883b207420e418d911206344fd87d507be16341e883f70b521724417841f10ca417c57649fb8b1a0f443ea89f4831b3d640c647d59a5a151468e418d8b520f4444488bd135e0fdc00286b5251252cc932818d044603743ea8aeb1a5a392420649f587ee20bc94183071825272e0bf817107ee16a439483d10b1a22f44d78d9928f214dc44f841f010a06ac1bb81ee89ff4abc35a872d2bae2c1c38b84fe937b0f742d488e3059217248e18680926336ac0bf48059b860bb22a5c04f0a96201247bc42f103d20160278b608cf3438c1bb86788d831ad494486c10de61cb45d647f3a31e51e444f80f51fc91ef640f8805241518be1ee862e8f5f353c2a28d2a831b0f442d487db22de1f3c8ba881d10c6417432b8aa5031a305a3c4d05d164117d621e8a62843b484c8ae4135826a1f0a0e1c0af028d03864de919713a9030645388b122de1e6c11089311fbd00a67e285f51aa62224176804f043a272c2fa8d0b07ee16a4086831507a2103440e881f22de1f3c3f9822322ba12a40708af90b1e070c72a88cd026200a4724815f0f7a1ebc6e780c08beb22244e5804f05da087486487890bea14dc58188f713ea128c69e49f587ee05fc68d807b08320c348b78bb322ba27ce048818f29a123de6a685451a5117d62d48b030b1e475c2e480dd10ca1f3c2fa88cc8f130fdc2d4831513e6163c0e183cf1caa103425484af103a207c8b787cf0446457446680e101c604c40148e4902be1ee447b878893e70c541fb825b15d527be18a884093db03bc24c49cb809e272c4444861964229fc66b8b60843b08744308dc3087a299210ec9cb0b8a27b43c38d0b0bd642fc10e8c1b20e634c24f6c5a913da05fc394817128f236642c680c90186227c29b8eaf010a17240f7886d06ee1e747fc49ed8b8a1e1c0bf872902e251e406480c3113e3abc04281ef1eaa0e3c5d4866920ea0a0c85c49cb9e4e42dc5aa48619b8605fa409c813062a0c1c58f481396a60c2c58b467987be3f344d8438d87da0f442d481fd0b1a14e46bf928322120b2443188650632066c0cc9175071a195c33c88130e1a0ae443047938b1e0fb42d4886310ca45bc3e7915d0446457c3c988cc920f1a04111488998b2128c631485ba782318a42ac3df07da16a42c685c921c6417c4324681809a1a0410541cf8b5245bcad8915d044641443e5819710a9052e1ec916b0162082c014814a8393073c0e493f490ab00a401346cf8d9e158a3d5c7890f5521062c6884090471444011470798da1cd40118c790e4e30fa27ac72719050706383833a809f07040278c8c838307042008d89009e208c27a81c090473bd44cf47fd8a82290a0e0c04f0382208c3fe8d16904f342c29f8cf08ffb58543fe4823809e3c423fec735066a008a3bad0af196917e621e8a42888f1c9c4c941c1809e)) (q (ReplayFast.packedGroup 6 0x3c441e685a90b924a0c4329175063a0f342fa827d2412213213ecef3137508ce60085f50b1a16a44ed8c290b920f447798bf2839f17d403d91cf000a073c4ed87af07f608cc332918f0b0e201439a80231c6e3552119c1cf0a6e001403d8d990d4d073e002807b039e0ae411994ff04f908ce7638232857316a42c685c910ca45d413d8d1484fb0f342d485c925063bcc18f8ce484670f34941831f1abd073e600858d18520fb49018c2710820f44367415fa3363072098c7cf1c062d82074c58f02260fb40e7823306cd02ee089858f07da16a418f93ad1caa207440f916f0f9e4574111916b009a04c405d80b102be03a43d887b881830f34941831f160501ee8e780c116420304552833d000a06f416b858d00f6030460089db02070fb41ee85a903fa17248eb82c910ca1f3c26b87930d0103068e782b914fe0ae4060858d239e040c15d86a5057a219413e42bd87b21f3c8ba916b0e9a0af436c8b7485770ae40e94103911a473c06082b90b8a1e1c8e692250b1a040c2e442b98182163415d8ad90b521724432917507b61d34431916f03fa0fb4941910922ba0ae43e1835d15950aee060858d07b216a42e488650f9e45d43a687ad2506380c67d40c1a39e030453f91cf085603060608f14846b2c0c09ac4a915d50306258858d0d4a030467987af0576334a060c6a507b216a40fe8537067a00140de85390a8a18bc724823519f60fb4359915d2b1a102c111804d06320ddc09a939f018112c644684b0846b01ec934414b8b52392431783d903fa0fb4359915d2b1a102c111804d026a037445886250f360a843e1823506ba052a09ac3d9230a382c38682b9026912c635296650e9234f203dc07b13b63c542e3888d0961171e08691cf0b8e201474745c78b8e1634a5a87cf1ca61eba2e3d1cf1642137e53f842b8d4a2d8208ad19b17e501ee2c6807b0b521724436879d022a39bc215407ba39e137c2d385c700f617d4540407b8bea01ea2e3c5f51645137e2e38b2084ef137c60e4115954a044c6004025822a480401241158bca09dc08a96328bcb045460044df8a72305a012c025022a5992012c115133e009490084de8b8f52e453f4541a39e2c8213cd55917ed05c63528b4c804b09e42d4858d0b9221948ba886322de001401284df022a17142fa87831802460c38585410e5205c40f690b082e305c41f095a310b20ecc0198c4326451506747919b1025137e13c85a9022a10ae60094b915b109e608a81d3a39e2d5208ac115240258949349625022a09e490083d10b8e4a0c0e9896484f304548e788572aa248042f24115822a25cc13bcccf135d045608a811312ad04568e7858d2aa22062023c70b28ad0096002827906ee473c0128537022a05c490081f1031e094cb3285a9008d094e5b08b551642056e9e08954822b009429b800504f20ddc08a85a902b605e40f8818f008e267c2e285f50f06035c7aa811d1f5d056e08a8025000a09e41bb85c502b62ea44cf82770bea54320adc5a90a6e0f447fc8df7103e063c3e781f1028a457c78a411584f20ddc8e7815a804b001413c8377239e171401285a904a6463c2c385c910ca45d421584df175217d43c18f55022a150403a8d7a84a700942d4827906ee17142c685c910da1e747fc8ecd0bea0fcc3c188e31eaa41d408ac115133d0096012827906ee473c42b82532cba1796765839b104a212c2fa85e504fb371c5b14253800a1544834415b94fe163c40c404787a237da012c33d000a09e47478377239e0b5c2e285f50f061cd47aa8023004a246c12988570f7d00961bb81bd2162393c0f59029201604c40238511004a42948e2906106d218c412f87e70f76056c0af858f09a209f240cca7f12aa2d546c58b20902732dc6608589066a3612129c253197e45b468b425383a60e6c40e916f233645741298ce883a70c8c0e947bf96ea2d545a3872704ad137e2d483ed22010a160cd8df684fb169413e85c910c645bc8cd8cbf07da442213ec8571d961724436879d09be2d5213cc5c50bea1e0c409800504f207e40ba81f71eaa421c13e82850f7d204e002827903f217d42e287831eaa00144b281171ade3f6a402c21f161a14e48b68cd28eef4714402826c8beb17144468dba84f317d429b91cf0b8a1e1c8e682788beb14dc8e7888d04f300142e287831eaa421caa885f503de063c3bb8279050a41843dfd3c721711dde2c682c907f60fcc5d045f58b5200140a2817502e216342e4886510da1f3c3ce85f5050a4e9485c45f597522e0c8af854d9cde250a2a0c86d0f3a15046d98cf08a832cf45f38cb31cde263226fc39b10825542215c8e323ae0d561f98774834f37b40d381a301ee0ff4045809108550d4e29f85391a450d2e1aa834a805b04c41a98831005910a626f899884ef0c6c1918c0083a70c644b94199a3222b1a002c199067a0014176945303a61efc0bf8a6503a710f419e80050b8a236c4468d5a83330cf40028199111a10a40cc833d000a22340bf81d30a8209dc8f88a550d4a48044e7427782fe09dc7d181d30b1a172443287cf240215042a641d383320cf4002888d0332150419e800505ae09dc365817f2c8616344f38fa303fa1724539886507f645d490181d30c52281c1ed85630e96135c33d8605103106662a087770b1a09dc2fa819910ca45d4431916f1026) (q (ReplayFast.packedGroup 6 0x3a3c2e287630e4636043cc88671afd0456180811513660e84696948b182d0e8608a91cf06020d764d984ab18b50456180811506ba473c1d08e8f03523af40b780390bb50f66009816f1c3e176a1d0c04f074212ac73b83a5114d0e864c98e851bb90e6e76b920917b10d7640d830185d604561808d03239e0c0408a89b3182e2bcc2c7916318d50c0618091cf235e013a180cad9022a473c02789430e060abc300839a857b17846bf42bb9bba2b2a0a3c3eb07de2aca08ad60d0576473c0a3961502290a362d394bb07ce0ecc0d494bd0b1e1f2c87181450a6e521c15e81f0822b07ec02781151a8e334460a8c670ff633fa08ac1fb051a0454682428d851a0b8c5f58c3719ae3322171cddd22ce24b215dd1cf009e051c57a8ac90576585457742bb9bba22fc3ce892d15a10a3660c8cd51a5e0fa40afc3791271051e2c491cf009e051cae283d50f9a1f3c45a881f10ca057c6bf804f0b120aeca5d83e7035252f4027892d08160a341bb85a728b2371c3918537184207dc15ec08b148d0aee4968c3920ba2fb20a3d1cf2c2a051c57c42af86f22b2a13cc2a3138104568e78c45196e0454a9a4277860e08ce1bc82e282bf00940af8233239e3624b0a83e719ea2fec6238409197108ce0278dd11911057e0fd85a50a7212fc68b805902b237bc0c78853196a2f94a0387cd0fa2205c424830081830304582414781f236246f783e7031e2c140af87f10a1202bc4298a97154e051c561415f916a213c6ce85150d324e0a08acbf907f232da060c727159501668e7804e808f1f9437940258182045402c833d004a013c26f833d008e01660af858d00b1057e06081159b56001202cc33d004a22241fb81fd000a06f408a83db04f64174839881d124e01645754115867a00940148aa5182210648b7811481830cf401280290b4a141c027888901822c3476585c910da1e743c48b5481830cf401280290a0e22242c680c104ee14e43328d2d0d86334a060c33d004a22241fb80290b4a1724164886510da066c8ba879d0eea41745f9407b8f5a1d32023c025009e2c82012c025000a01ec8e78dab14fe011c01291cf0855011e2a08025804a030402382bb000a01ec6d58a8f063237a4575402585760304023800500f600946d5823315f22b2c0af919a846700146d5855104f2063c8ae815f8fb645d433840c1800a01ec6d58aa5008f030415d83cf0b1e0fb4012833d000a01ec0fe84d1037a057c3598233124e011c29b89bc82bf0f3c2c783ed03fa134419e8005037a1acc493916f137a457429b89f28183030415d858f004a043416b833d000a06f40818c1d0a7e301a060c2bb079e009419e800500f613440de85510182057c002855107da09e40c7915d04a745bc35940c181820094002807b0aa20aec129915d031e3e6c13cc09129a1094e8b784191821088645388b122de1e6c110415f808e08ca060c2bb07da09e4060833d000a01ec6d584d1037a0f440af82bd103a207c8b787cf22ea08cc129858d1c6e466c57b415f85760cf4002807b1b560f441f68279018216a426881bd0b1a0abc0af915d044614dc0238aa511be1a0215ed58d275a0c645e6415f8b523f4c431916f02be2fca15dc00500f636ac15ccc0104f72b643528cfa84f3030419e800500f636ac26881bd0aa209e41f683d104f6163471b8047160608ce2c683ed0b521acc1198db8808f00140bc87d71166011c32b427b87a20fb42d484d10b1a0abc8ae822304f62a8c5f888dd17021a048d0876c84f716a41f684d1095212bc13d881d103e1f3c1198ada84f7360c5c14279800a01ec6d584d118020f6c13d88a711621e6c19e80050b1a16a48b781bd15b209e4110c233044109e61fd83f30bea3302119d16f03fa088c493868081830cf4002807b004a36ac08685a902f20b5c1c7809104f20aec1f682bd018216344d88e370a6e07d40c7915d22de0ae2060c3ed10ca21b411987cf22ea1e740c7958d03ea14dc2c695ef0f5a030215ec3ed037a1634157915d031e07d429b810315490aee2c685a918020aec2e4853703ea063c13d88a722de08841f98cbe84f7482413d8cf88577218c432916f22ea09ec65e919b1a1109e6002802501220e3c03d8dab02f215440fa818f04f20fb48ae916f103a0abc9d682b98d662c0a157c58d1bfa309a13cc00500f617143c385510b5205e42c68c0107b625f438587170e2a1d2c453916f044256cc1f98cc10b7624aa119c5a910c621948b7917522ba08841f98cbd1586465c5f2402585723a3c78880250b1a0fb42d485c904f2131411087db22de45d440e92091cde26ba012cf1107da0abc15c800500f605e401286a7071e16a4431886522de45d411180dd0ca208cc312873512761ab41d9890f1d350ae603d8931055f009403d86a71e220abc8b7881d07da09e443586b312850abe00283ed071e16a40bc85c522ba088c0c780dd129207cc0f786510aa2023c044844d1d1e007c15786250f061cd441190a484fb1c2c4be427992e612ac608425384f6339211fca9904f225a2119c23f0e2a21620e7c53f15c101ee03d800504a6463c2b4856d28c608cc0e791cf0b8a1e1c15c9075164209f41d042b9903e45d45ab84a91859094e8e781cf04a509f61f493ad16e508ce0e981cf800a01ec11981cf2956463a119c58d0466589493442338466) (ReplayFast.packedGroup 6 0x3a605f8027020616a406e83ed04461f6c8b7881d022a0d0c074411587da0f3c08a840c8207082c02c80bf004e03ec0818131103d04562c7821a817f009c06e80bf022a16a41f6822322de20742a68aa4817f009c08a85a901ba0fb4111916f103a03ec1324027804e0bb203dc05912a9009e15c802700f6052405f819f026a049c0d38cd71df9069e3528bd6824f318c60886b52bae4e142c785a9024e417429b8899103d04d60a48aeb156212f455240bf829201ec0cf80bf034e04d466b8c2919ae0f3c2c581fd021a06f442188cd015e105c2518b7d11b2003209acbd718f2162c70187cd0f9e45bc45a88651ca645746e2813518d9069e2c58ab1034e0f2c27f830720ba4a0c40e81cf094614dc58289a315bd069e01284a3156d02fe0128a3715d6163c63189f5193a34fc05f8c10833f052402c819f034e072c2518b28833f016411a4149804e177435c90ab0936005c23c864712d904d66db850f0bbe34aa013c0271a2a009c86240bb83562382013c0bb184e067c01380bb16060fb4142813519ae34f209acc6112720de461e40bb817604d419584af1a39009e0cf80270292309c1428ce507da0de449c8d3c850b009464d84a3192505265818027833e01ec09a84d1004e02ee2548c10804f0f3c2c782d707da16a40fe810d037a02ec18f87ff1caa207440f8155029245bc3e7915d0446233426b8026846b2184595420b80b22c820cfc059004a0aec08a819f163e2d7c70187cf103e24b45a2419f80b22c8408a805906562d5a081d05d166101ee03d810315a22fe43528cf2820701ec0128103033e1f5c45991af073507d602c8b54833f082c171418ba2de22d40afc8e92b65040e56c807b8316040c0af807b01d2052e8d78c1681d300945f0407b82be01ec071d1af0d4a34b205fc0bf079e163c1f685a903fa41741838843103a3954106916f116a249c0aa81490162457411187570a1e038c75592fc817f07f43fd83cf125a03a440e407b82be009403d86a5192d01ee012807b0a8a14e40a5858f191e380c05f87cf0ace394c63f414b804a052c4448cd71939052e0de80251962163c0a5407b879e163c1f685a900f60f4a0afcaa502be2bca0ccc3790509057e0af81990c0241720ccc3cd033245bc40e94e1055e057a0ccc58d0b52066443185c90a8a2b820cccab1101a45742d483ed0446057c1e6858d0d9604340de81990b9235fc2a2819f15c61adc565832d06f216fc1b6419f916a01340fe87590eae18a40fa87c3033e0d9c198872a83eb0a9415385788333219443691750f3a24b40cc419f83fa0d9c3e1832f033d040e11a835d020607d460784a3180907d60fa84a9181107d6ae287cf103e24b42548be88207040c0c58235074235342c6823506ba0fb42d495c502b21f3c72a8865060e17242a28c5707da08d42c6835d02b2395418c95c50f9e207c49688650f9a45bc8ae818f1afe0f3ca708377074a357c36383ff01da2f3404881291d6207d21d2ce5319b10e861ae83ed06560c7c72a84af02b234621aec02506ba2f6c2548bde86bb0094657832b095e323a15dcb3716262cd41958a768207016401285370b1a040c15d8b550b52172443287cf04162fe4171d5c517b1082e701820b19e6056464342bb95b2040e2c68537031616a42e4886510da45d43ce8103125a0d0c0cc426584ca2ac2081c5370b1a16a42e4886522ea1f3c1f6810d037a009415d83cf07a6083405782e302062224186841716f1040e16b810285c70f3c03dc5c910ca45d43e7807a8577009455c92091529062e02c818b022a46bc58d86a516b5069e2518a7a831700945898b350d4a29da08ac05914fd03de0c5820309ed016602c84010b861cf408a8201004a03dc4a381a7119616848c3954b29523144208936101fe00ec93c887b0af61e2c8ce41a780b2100407b8947004a0f948c38109080252ec200873d04024a4c0d181a681ef03dc3534279a3de36420d3d5a92c0255c202cc11500b203dc7478551098606a44708025297a03fc0bb81f103e63aec047839280b3016415d80f7239e013c2558f1105c6333202cc2bb034e03dc08a82150752170402c822b04f2063c4c98301865a0de4930428d84560cb41bc8e1a84f326646bc95451315069e07b81a7051a09e42558c9117d10a364ba84ab1825069e14682bb034e52fc25583a50f990aee76980f713750a3658282bb117245d4146427981ee25ca0d3c0f71376016407b8943132607ec07b8ddd11720fe48e7898282bf009455f40f7ac1a03da093c3eb060103de07b91cf024e069c13c804f02be2f9213cc0f71999069e09391cf01ee33340d38bf282bf09e4618412782be03de08a96151c8a049c8e7804f06ba03dc60f8d3504f231ba1aeca9f15ce2aac1d08ad2851b2bac9048aa4834f585466b870682bf04547228aca81ef342cb0a8025194e03dc60e4127824e057c1fa8ddd1172069c0fd91cf009e0cb41ea8803189a0a8c60041a7824e04547228ad882bf345c093c1270e4e377445d880f239e013c289885c824f0fa401281271a7e32c40af8c28824f04547228b0481ef163c0fd83f506f20a343fd9051127202bc62e80f7034e049a180c30707a508ce1e58232822b04541808059239e34b41ae84ab132225bc1d0899a8813482460b43a186f222a208ac1152526063c20086230602)))) (q (q (ReplayFast.packedGroup 6 0x3bdc34982bd05b641c215ecd031a2a167c1f1840f028a33ec33e833f19e10aee14382b9800a53ba155c31307d64cdca7342a7800a31ca152d49911790a460028d4a850f00144db4285800a357213ec0051a2109961d4822a831b473c59c415b839a384a07ec66d0d45002662193010d8e03f2002c18d02b606340028291031a002417640fd81fa0c0a056c26502c6381c0568017018d09967438c5107660f8c1088e83081d02b62e0816f02c6381c5e580ac844752f475e81a907b103060608af88443111c4dd41f3865a0fcc1ba4197884a065a0cdc19b0a2d073e29b8e34839b073c68b4135a336066c0fe83cb09d60de41968134833f12fc327418d88f6128c0c641978e222e720c6c77b19e105fe2ee80fb0d7235d20aac0af057d001600485f9001205fc0ad8a65001200140ad8a2302aa16a41e5819902b60024519415580120554004815b02fe5834403415582b6279a075c1f303ee02140bb40a19dca313c1f88cc08053229c458916f0f36088c3f68e9c801300240c694530051013618a88d2805302842d48265009a163c00481bd18b233c41fb83cf01d6325401488550a6e14e41a9822102f209f48c240eb809a099467883cf067a3474217881f293a5382050c04d031a013eb068b58809b0634004945304ca0024026833d0052222402785a50a7e36dc431916f0142466c42a8cbe81430a145aa404d809a128c67d404d809a128c64e404d81d60fb42d48265079e163c0cf810d039a24b41bc881f1bee4144b2b87cf009a065c050931702aa128c48287aa839b128c66640eb801203ac0278b3881d70634132858f050e14dc29f854501d6188c5a38b67107a24b4385881f0f9e4c5c0a2897c81d714dc0c682650b1e20dc5b58cdb107a461c949870b01d6073468f4287831a099414383eb054a188c5a3892d11ee2d82152c2652c1a2d1c5b583790b4a438a143d60d16610a161f58678831b0a140c68d2909523472142c18d094645fa0c6c23f031909ee2178d1c831b09ec695827b050a09948dc8b5918b233c40c68d1c850b02f4004427b847e002405e8285050e0a942518c9d04f63332152cb39168e32440144285850a0a1e2518d3e850b09941ea8009017a163c14284a3199a46bc696916d1a661fbc2a887cd114e4c5c3a591e724810a162518b6084f745b401442658012087c44540f1a30e4a4c07881a316961592129c39321e108fe35c80fb2c1e520211ac12502c60524326421f819a0f8c10881631d0e2c4434f421d9d5e14ba05ac5930169086e1f6840684170eec1a441f58b261e420e7c507066901ee1e5807a8397259c3c641c18bda24a20d3c8872a4103a61f680e8833f0adc0044029867a00a20a0c1410381056e0de843c82930314155413587e20b62098c2011dc5049e2dc8ebe822b1dbc341407da5ea01f2027c6fd009d044e0d2833a820702442b2960f017f0b840fc4059a35e2b82029c8a7116a009e5ba8b6d16d500260048c010012009c86c8052804f00240138059017e05cc91980c91dce209a05fc0590012599202cc00900b21634029812710e90206309871a80a7002467d402583322fca004c0091dfa3042004c025017e002425589891202040a004c0bf004e00242d483ed24120454453916f04460374096812b010a20a2004c027021a02fc029850700b206f40128b39241241cc459879d10f224b409881130d262c3c0488b411d82128c8128f5101021e940044131834a06ac5858b25113e0a1a089c1730aa2130c10a923303e607c41d580c3010a26b205fc053004e02fc012858d193a34b4388883d199902fe0b98ea7246600ec7734053804e016405f81730226014c5b585a90229014e08980bf004e014c2d28173022b0fb49048149116214dc2a34053822601640ad8027017e05cc91980af022601640298114822734cc2d283cd00b200945b08c9d03323332029c027017e014c1ff8215075a529c7a98052817f044c2c680bf1d1e20dc2d483cd250604d418c8091178502fe2c68113037a02fc1a981278b521fe42e440bf817e34b2089c05916d6009402c8b0d1d9616940894115912a2cc203dc3e926c9014e02c8053021a3a3c7628e6f095620748b7919b1999014e0298e8f00f626ec8b6899280a701641e68027026205cc10a923307520eb408a83ed00a634cc0938685029214dc2b1405380b2009c0b99233042a0ea41d681151f4616341f6817302e248240a488b10a6e014a0b8c3711a7d045605781150b8a1e0c2f590bf0d0a2d820a4d2090d0a229c782916f06ee0872098c0250b8a04c43c186931816431a098c02500b204c42e287830292087c29c818b1a5a229c20441498b8a155c858413587da1714164841f031e0ddc2ab81f682633e8c7658b0d0227044c2e44127a0e637a4637831901f6583c5e2411596c22254a538b30822721948ba92090cae3b0c59a4103925a264a05fc2bd071902d63888e77245a138a013c0b5017e163c0818027022a08fa013c02701ba02d405f8059022616a43e687d722de22cc1aa8222822b52d4214411382e22c5a081c0b5004e037407d81030b5209ec9b78bd10fb653b2081c0b503e903a61fd83f7189d02fe56c80b5820602fc05a811301d225ca081c0b5017e16a401380dd07da094c11140b580b203a458c8059017e03a406b8103016a3822081c6a512a1) (ReplayFast.packedGroup 6 0x174c1198c3f085a3332029c7510d961e043b9875102be014cae98b6082bf1dcc1f7925528fe1b5483a415d954a02f43b982b08053329c6488c82801b00143a8800d0f06236c0ad8aff1ab2308c4a983ef24aa51fc34c80051a7235442d587510b361bcc0ae8677078a382c84b934b005100363a8815f1d2e2afc5f08caf193a003405e8b38801b166c1e781fb11ce06f4086817f185e00344218255172d057e0af8aa50ede46bca0c8c1682bf1d440af82e115f239b48d794191a890b86a0c80bd0ede05fc17082b1856229fa170c233235e334a119c1fb07960fbc1bc832d0e4e08cc6ee95c3117222ec6358803101e50520afc3ef0ea21e040138b031aa6166c05e8b73235e49546a685552806167485885730a96057a158cacb055e3972155cb4b025d0a360048e8f297a0aaca5d4289a12642d423490ac815b02b464640b98d3633c44d38c0701723472137c0050d261fac86341f5800a1a4c3f595cd2105074e2dd83ff09f60bec1588dca838726544c0846d08ce44ca0cccf5d08ce439a0cbc00506f506360028d268283472c4c2826e82433d440909070822f314c61581f51865045615d859f0012506c74740ad9a0607d465f409d8e361a2cade4025800a24da004c00929260aea004c025057602b40048e2d013a045c0c682d713123a5c0a088e717c2327418e811482832f5464f409d815a0aec748800880f71ae4083809d29010026012800900f617ac4848781004e42fa08bc025191901ee00482bb015a0094646898905c2473c3c78b390d2624242f5807b0282223c802816f02c607a46218f4f022e3f520a0c3ed1942271c64b4009857600243c0946a80f736843b48be1060632ba022c4bf0b26065a012c0250ed251ac15d4027804e1de43b78d5e804f34543b58d16804b0aec05680251c5a050403d8199008a473c2838027168e22e41199175063a39dc59091d916cd01166748b7506f2011461480b91a7d06664c989bb12aa16dc1fe828c80f70f2c0568e2d0b3e16b403d819919d2070ca0b8cd283871c442c98e770526229c191831d22de22d45cf8bf31c4209845d74141857600940568e2d039a141c7094025815a00940e191cf028218241eb85ad00f6066467289c71999070e0128d15197e345c6ee88b922ea574c67d414196ea2d1c4aa81c316e501ee4c982891375009615d859f05c60aec2da859f015a074c012807b19a626cc5b38379008a305c05c8d2c80f71c4473b88b30f3a05048e78b4716e60ca403d4141932625541f48045063100961eb85ad004a0664669402587da16b40fe83d70e7a07fc25f87110b2639dc45388b3102e1e7423a85850282111418c8e6f00490c664c989b912e60de472341d3857616d42cf80ad03fe340c25f85931cee229c0e9916f197e07f42d692ef102e037423a93f2860719fc19483ed278236fc2c98d2c85c315542da8a1c80130aec056850703fe0f8c5d78e871cce006400442d9800a1e82162c00517910b060028ce081730c7434280b9058a4822109c0051845070e1948232831700145b740ad815a0aeca498c2f0576524c056818b04260b6474b8cb10b5613d4a2c8e8913d222e20c5c2bb292602b417081c305820f4474b818a85c30aec05681c305c20b62176c779195d062e0c58b3885c3167ca4992bf167216b406f9173195d0b6615d80ad0583524c64641c38576524c0568988831716b445e415b800a32aa056c15b015a0aec0c592bd0aaa31aa0adc2bb105a062c15d8213015a39dc4538c792a8630fa056c18b0576084c0ad80ad0582167c0e142c18ed2174c15241c3a42a15544d983131a9e08cc66940ad82b602b415d882d097e167c90a853712c6070c1899094838739dc45787f52bfa070c5f9415b83160aec283821302b50af68c0822b05570ea49e642a58ede353a109c40118a205bc01c929a815b02b40c541c3828a070c109418b857a0b040c582a516ea2cc43b782ab16ce476418c42ab83160b045ba82bd0ede0aac2cf84bf0e22164c73b88ad109248545ac853705d90a964aa818b85560af416083d70b5a0b840c5855523b20a9463c8bd70ede216a152d4511179062e2d681fd0b3e0cf434982a518f231ac3b784bf0e22164c73b82d9218e229c18e88b50316205c5eb947f215a11d48b286990b96294a152c3d705490b8616082bd1376260c3b782e123b252a44b980af13ad0b8615e82c113761dbc2d681fd05560cf477689b3114e22b425f87110b2622d442488170b6651fc23a89a70d3214ec529948f09c10b06155856105c20b0415583030aaa47646d0876916620c665938b2086070b8415e850716e62d9c3bc84bf16b22d9c73b88ad1092164c38881df05db13742128b6085c30aac2b082ab0b3e0b84171c55528910b8616082bd0b5a0aac19e86931dfe0b643bc8d4d0e2235346948d3d0f1e0b6e212909285b30fb41eb88bd081a180463542c192aa0aac2b082bd0556167c160855523b252a46d080af0ed227644c142c187da07f44dc89b31306269c3bc8315097e14ec30d8963058205147848972855700145b782bd050e00141eb833d18e6573415542bd857a09f4283856102b50b2600295ba857b313415e8b54857f34f42538d28857b267c06f82bd23b252a416d85eb29ae0afc7f48bff0d0a33e215fc2db0bd6535c7f4867f0cfa2fda15ec2bb067a)) (q (ReplayFast.packedGroup 6 0xebc09780cd03e200040b3448d813a0524097812d0196033407a801f075e1ca40008167290e07c419c85511ab61e1ca97843d218d059e265816703d6168c770420b85a604ba04ec149083a1ca449f809102921074394808525e6022c26589eb0b7207b4297948707560ce45d18449013a19a48f387770766082c16a850102460be425b8015087a440a04ecbad0eb615bc378407d829210740458eaf0996024404280eb097601f4a4389eb07560ce404e84be80fb052420e808b1d5e2c4407585a30976132c04283af012201f40f48ba3127e00042c2848d0de2375c25fc43d032f065c84144bb81220524334808b1d5e03ac00a8693087a105c89340eb8aa203aa25bc091064912c60f089ac895f160ca6744ab800a0f44a2244a986761dbc19844a3850209cc13f908d20aa4ea47a3447fac2a003223dc66d0df21814392446d8ede3a941b18488800b00145974447800a1e52192c0050649111600287a88037001400d443d800a1faa00ac005002910b60028b42885700145b84429800a57aa20fc00518191066002958a882f0014ae64411800a526a204c00527d90fee002941e87f300145e943f7800a34e21fac00509750f960028d4087b3001461d43d5800a32021e9c00519890f160028ce2875b00145b243a5800a29621d1c0051a010e860028d06873b00146a8439b800a2d421c6c00519ed0e160028cee86f700145ee4379800a32621bac00519150dc60028cac86db00145364367800a29aa1aec00517dd0d560028bfc86a700145ca4351800a2e221a7c00516fd0d260028ba4867f0014550433b800a2b52198c00516010cbe0028ae8865b001455e432b800a2a3218cc00517710c460028bb08607001425b4301800a317a17fc00515590bb60028c7085c7001462442e1800a2bf216dc0051a910b1e0028cde858700146ac42b7800a344a158c0051a750a860028c7484ef0014612426b800a3152134d40d03ed06de1c0819107da0c4c06f81b684ab132435893fc84a70e641a8834f1ff509361768c8c846711fc5768acf1572385457241f38ede2c120efc5b50bae14142ea41cf8ef22c0a0e2c0a30246573a0cfc3ef0ede23f20afc5b11bde03e47e785d482b31bd43798477074505562db892302a9005e00b8479038905562ea960d0f01052e5d583c305fd03c639f87410bf9038e4ad83831315036e188830d133902f67ee866880bf01842264059800a2bfa029c10d02290136247851c8093167c795404584fa0036002800d056e00a457f8d5107ca01140248d592c1a1d245b74049800a354402282b700922dbc37080db18e657343b488a91a7101260028d51008a34e400283ed0d0a380c163849f0f9a0a84639862522de367a022c0051aba236c69c800511863382014c029001a58340228b6b15f21d246a98e2d18da017c6994045ac1a16d40228049009a014c5b98779232e2d8445787f5063e0b0a029c749046501362da86cb1c5a51047458537039e017c0cf8d2c80932ce40248749195d01267168c2f12323272022c5b5157e011458180491562501453f83ed055e391c7458696809319fc3bc83eb060e0a8c1ce8aca808b16d4a208e8b0a6e2bac579804515c100a6006802915f239b46d740298052501400683cd04d601340fd8053196231e46748d4f05460de419695d90091014e0068029280a013413580530b6e01643b489230ba901666f7818f06023334a3b8cd280a73a5c64188c3193901361e68b05157e2b2c558876f04ed00a60068029009a506407187690bae14dc0cf82a4809b3a5c3528c9c8053003415b8b0514fe1dbc0148b030f020c7c33f85eb220d00a655f802902fe2ac2014c1fd0ede0fbc1e68307054616cc7458af30c3639dc1c288a7115e2a3c3e187f502aa1592006c00d00a600a46ab8af9000a35442da804d04d246bc7458d44809b00146a885b50efe3a2c69986931a8a302c07982db1a4900a60028053001a04340148aff184624446ae80591ab63564b068b6f0b5a01346dd8c7280b3001402c8b6f0dfa03c463995cd19c254741298bc880b300141f6805918e61adc8e8865901ba093491a87db22de20741a187690ec21c8c0f98ce080b3001409a8ce08053014c006802900b25014b0687791e2e1b2c3c08ce918f2174c1bc83150c36353a02cc00d00a600a405e815f0b6a01642da87791d16514c0a540598ef20434745825516ce056425f896303be016212ac7790b5a46bc485804d18d5057e3bc8b750fb233a205ecaa5160a057c05e8a7e82bf16d40af94531561057e3bc831507da3a2c57982af0c3500a6029800d02be00a4b0680bd185101264048e74805301240148e2d28a6309a119ce8b1a9a1c448d78e350ed251a2014c89b0052245c5b940298b6a3a2c01481cf98ee31aca208711039d00a62da8e8b00521da42eb8537033e245c6a640298b6a3a2c8d78d4d0efe00a483a830d178101265ba8d5f07da00a45e7804902fe31e2024c30d009216cc7458d4e82bf2c0c48b8b0482bb022c1554053801a2afc6538cb100a632bc0ae960d167105763bc88e717c204342d6804d28a630ba029c005122e32aa014c5652c1e02bc06e8d67258a48d2006c751001a1b2c3c0802900a62be40028d510ee646bc8c58d4480a70034014815d000a1d44365878100a6057c05e8c2282bf16ac1e58773280a) (q (ReplayFast.packedGroup 6 0x2c447888db015a006c143827d01f2020c05888f10832166481b80588163049465782c71ab6339c713859905b6104c17040838576583415d83a1015a006c07582bb04fa10645f181250106356c170841f000d020e15d80f902560aec041827d17c603e405780b107fa1ae4a6284ec81630a840cf82fe81070b5c15d8be304fa106419e80ad0262093c12a822300361dbc16b83d1024a020c40e881f116a1f0c3e791750eaa032c1188fdf1ace382c8c28133029a181437d80b106ba1e7c33d85e6816308c41b2869d10de094444280b101664b7a12ac2a30425093e20c833106da0f1413b8381060e37fc1584223815a006c15d827d0ede2f8c07c83d10106207c8ba92b70e9a107c3b78083103a1fdc16b841904461a64a5990270f06106a111c2e903530c1c109413183f612a4065c0cb065d020e82e8082822f0f343b78901081502b6056855307b102b60d483d90c4604c408b80ad2b220c4208bc3d90c463482056c269049e0f6409880ad1ba206a4a5e81051fae088c311838d2c2a16f412a8495022d09a612794bb076652f40d481f1290e126208bc5d70ed248542c381451ae609a40fb83770512045c1e889a705060c4c5628ab72bfa2b72144c299038509a60a285d70ed2079c2c08269062a0a2477584a7055e0adc63142af855e2ae2134d49d022e0f441348eeb05062b82134d0d722560b7c876424f87b204c411194bd0c4658540d485bd1a4209541278d73072609a2127c1a9215207c2098c5bd1d1502b66e881a9297a04147eb94bb0766088c1c69615015a07c4a4381c51796023c65f899f17523c3c6268cf1049e3ec42318fb2815b0f64a5e8d73035204c40fb837701fe04140bb81450bae1da40564131a97a03fc08281771ae652ec1dc86232c2a06a40f3803102623bc49eb8ef721061a6c269c99f094e33ea24cc08f17950f66b0a82ba871b188c0d48941035252f45e584cb1746112461092db18424b9c33584388677025ca7d844b09310c5618a911108de444a18ac46308ca448215bc3cf050717fc3db4125824a1b2c8e7820f846a107cac34125a39e583418a83d9024a0adc0068283003504961ec8315256e1b2cb068771239e005400d8283071a0dd419d895f07ae053c458879b041e36246f780af01f205245c981251c3202348c943a1829237bc1208b92856f0b8c1c682b70742220419d43d98d9658348e787710f0a0c9611b832520e90c5618a80cd118203e40a490331bdd0c5672f8569019a230407c8eb685071de436592b709a60f64141867d062a1422269c77907a24adc17f832f065a0c541f5867d070e51121ecc59b0ef20f443a688b30f3a134c82d83d88a1357941bc4505a09a3e4c0df90188a0313fc22c8f8a89ff13dc23784571f0513de23984710ff90f4e1e883d289eb15ac9d044eba51e10e2271c50b2239094e0c3825289c32d8467d8aeb21de34b226fc44b0ab506ce0d980f689bb3cc42328f3489af1e1c6ad9086897712ec5d444d187160e0c65f44cfa22a12147dc44c58a3a133a25fc68d03222d7225dc38b07022e7a25bd1a12ac511ee1e894f687a71de43648d82870b1de4694435b948e460219fc56d26c50cd62b6935286233bc4a0d430b914e22c48b7879b243a52bc4664301995e054c578416187de0582137c4c309960622135c59b1c1d08d611a8355062a0fe211ac30b063e0b8a0e6d1070dae44120d5c335039a34320aad60d031a1b2c3c081ab02a9087e3b98d2a82df376c2db859f105205bc5238d928357057c2eb41a58ede0f441f785ab07160c8c711800724fe389423d8256832f17a4347416796e619f45b0415d86fa339207bcdf91ada06fc70b40eb837a1042065c33f05fe12f419d409d87ee0164352821281070d542f1835c80fb09f416082a729c60b1203cc3df0f65011603c87a511ad005603e821f008a08dc041807d002a04b407d80f523ce50e404e82c52ada0d5c22788b71eda119c1ad409d870a09ac18894e307a5020e04880830127356c3c38166810702440428149162201f40228d6507be00540458d7723ce562420e808312922eec26382c503c61aac2fd85d9269a0634049872f08c611bc2519112810702440428149162201f40228d6507be00540458d7706b256242ab8977089a199c041818c80fb00540a485b9013a1074394807c813b052400a809d01d616e40f7821f0b460574096812f01ea032c5a58165075e132c21e8693034a1ce43c180f7024e11dc6e5823b032d069686386c111b5057600a809d029203ac6ad878704de1e1c6ad823702cd02760a481ab1d5e06940ae4015802a087c04e8234847f0e7448982c0846b01141c7943904fa0b14153830d23120b02108c977253d005611f8015013a0c0404880451d0e03341f1823504210c0600a839285db1b7436a86e322990a0e176867d060100561c78d5b0f0e0b1414180150cd2147a00ac283071e356c3c38149083a07843348015299e4414266824301ce0c92141c38f013a05248e28283083a078496b943d299e03ec3208b8685070b14141863b27b204b2141c7871ab650e4a2982c90e6a45447ca828322191236378925b0ded027604e81ab03c2069415541678cd2005485c409d813a16e4097812d091a032c06680f505561ca40b381eb0aa2168c799849105a61bc414c95c882cf027409680f50556) (ReplayFast.packedGroup 6 0x4052071c0e312b904a61c18c7a821304241c5838906e904261a4838706a5027e1f68d1d013e2b8409481b71a5236549688108836f027c5708d1d198e543c3e6916f0f9e207c094818d1c5a34ac23695b2813f34740868115013e006a0ccc7510331027e0c68cc7036e31640fe8209065234a4716809f1a5508260c683ed041234ac71689c71a5107f61c281b718b206347168198836f331c0c6831301be0ccc3b481b7033104a61f681fd021a0f3ca8787cd0f9e1e6c8b7881f18b20c4c06f836f26ce101c09487691a564a243918cc7293a0b9c1b98277976a08dc603426ba85a0452134c6e3229d045e1f7811684b710dc30c8434849b1cd401190591a55052e328814a845b084c106c2b9002a0a1a0cdc59f2536103ca9b805b045903f6014871101f90446635836f1a5903f669184a71a5900a60148769087a51ac21e80290ed204445118ef701fa3bac00685530bad03f6126843d005204445118ef71d2e320c3b491cd185e4a24391820d1e062afc2d980fd0e8a1d0c65194dd01be2f8417380cb0dde302c0cd8c94822306f40c38abf00521d0c64e8ca302a2401464a91e90c9500a64a6843d1dee093401485b701fa083408888c5157d00a677b824d1e0600a455f894d087a50b45f089e311661e7412d905d185d096e21e824d0ac232c42cf825b1446506c0bf425b87a2240c641424d995e32542528c9c841b473c617820d157e0bac08a420d993a096c1268caf040e3bdc64183f11b2a083212dcef7087a096c7178e9684b7081c77b8c9d06de083623f8eea8223328c12d8ef681fb0fbc1f58cb1294230ba014cca30b263bdc1e8843d07da03f423d840d02a2207c51187cf005208344c480b7193903f677b86cb19461c3c386859307a2239c21e826913120c4c6178e2d190632c4a7e81111d4a51fc705862901f909a677b83ed194610f4014825b944620ec7114029840e164c1e880290b62154c27a9441196232742d78e1d06161f3498f820c84a332bc3888d4c841316bc2784079875e01e2052c2bb17c60824900801b03961564052878305921cd446d914a814b0f845f1873d2526100412886e11d024c846b4825b014a19cc1d3425587a20f6c1aa4251a526018c8c3424f854e0c24109424186d23f22041c08305b108c61ff86bd1385089605584ee844721a43be421f853a19a20d6c0850961067e27f84f70a023e020c1cd5f28223392099c4bf0d1a332a085c5ed0e610416904821281ff45d490483f681972f043888b9681730d3c19586a50631012e8fe8526807f060c721403d8936012c01e840107ce0ed41d480ad0106006c2de80f9044a00fc05c854f0bb2125c207857b0a6a032c3e280ff020a067c7fd4105847a188207fc09b072e225a065c5d9081e03e400d80ff0bb2103c065866b0866003c009810500661182082c66b0866176494586ed26be228c10f40ff8bb24a2c059876909a6250c71189b2817300f411293fc807f020c01e804b006e00fc018822501f2003c20083fd0b7a141c24b857b0a6a042c07f404b807a0ecc082804b0171041604185bd094211e4428404b807a0ff405685bd0a0e03e408282251796132c04a8535021604cc6f183951076420483c90531e8a012c83141338b7a00f41128bcb099614d42008083174604141fe810b27a602b407c80950a0e495c07fcf39029a1e0407f813308c103fe07f81338dda06043ef40ff8d9603fc82b909f21363d248448fa10c5a586a07fc44110722114365818107e900f601e887d007a16f417284a0817303fc78c8bca807b06b401e80ad010616f48e78d89254e08ac11885d92516498c3b4813307c216543c78395107641e483b844f017104ce29b8769031e0f2400d813307be088c05989af128652c44cd897f19ae25ba111c3df0a6e063c1e4801b069a035c3b491e7043e33c43e2921108163e74410811d2a99087e06b82791f42113c7cf41338036061c1ca883b0c4e04cc09841ada51e020a0c1c2f5007e45da0a7ccaf029e0c02084c21f19e100f69f581ad007a02b4041801b0b7a126c8ab80f902124a3c0c182230136090412793db08c1093e3e2897a848302b41cb4223807a4fac0d685bd22ae088a0c1d1fd093603e407f818302124b345e5801b0446026c1cb82410d261c8409881211e8a08cc038844284673db483b422389360424966823917950666678876f1a5500f604185bd1b124a9c11580ff007a060e2cf859527e100f604192a70b7a08ac118887d1b12473c056801b0a0e088c94785d924c64a2c29287810d96479c01e87c50046420483c90770c5210fc41c8845060612142418f9d20fe0b4c06b403d8f02006c01e80390066384423086ed03020b540c180b3047a23ac0cc423181064b042929262845f19747fa422381064a9c43e80ad072e067e11e8394829b17649454133894e01cc119900f1e5e113c01a900c82631a4c0c381831dd64042094c9a71a3a04962568d288197129c2598d3c8167267c1c0899281631cf42bd84771b96049a041c2b9050e40dc05880b304fa020c056837901961da46ad876f1ae20a12065c01b04d60cba059c28704fa049467388f1083102c6143827d01f2020c0568597003602c44788419206e02cc196837107aa1dbc1c0811720a2001c1bd80af0cee05240948e19006608ba059c287010603e413e80ad0036))))) (q (q (q (ReplayFast.packedGroup 6 0x7b4049816726f651040f381ed01be0ba404981e116ce0394108959112ee0cec188805e81cb039426d416781be06b404981e103da0ddc2eb87691a424a4c53f8b55168e059c1f4800681bf037c0b0c0930b663a2c4b040df82c2037c334416182c2024c0f081ed0676018422685e9070e022c1ea8248870f0cec91f80231d1e0cd41f8433b8676426c8538373211905860f3809303da058406f86690412079c04981ed02c20cd61d0836521150826853833d2119058601a825a81bf05840d6809303c207b490a856b0ada0f4c104833501be2b6219ac085083a0f641f340df8bae1dfc3b480de8413024c0f685d70efe1da40f092150ad60f4c0b081ad06ee3bc405d87230412025c017833507de24f219ac5d70efe1da49c980dd1d3e0ee467e42098bae1dfc3b485b3242a15ac20e80ef025602bc56c8d670f9a387468b4161835a024c0f081ed06ee0fb419a85b3242a15ac2c385d707a61da43bf82091de21c8c0b0841d01de0f44205812b103a02bc70e9051160905861f789450b5e0f440b04209812607b42eb877f066a06b40f08377070e0824747438787aa003219dc33b070e0f14844433ba1320dd48454209841226ea19ac1ad012607840f683350b6204341f68377242a15b477885d706761c8c3b4877f005e4e4c06e8e9f0ed234fc6f98b04866b04340d6809303da0ddc74785ad07ea1f8c2eb8769066a573c20080dd2725100690e8e050fb60c8c3e78a912a1e2efa1fac10d1d1e024c1bb81ed041316b41e8876f041249fc40e869922de523490e43359ca20fb47fc881d103e45bc3e7921d01ba0cd41fa8ab2866b0cd46f98d67015e1e9c63240df933e345c67d80df11e639fa06fc0dd01be4a0435c8c4c87eb1ae494043f1a14e143c81143ef933e1f044dd43e78b6627b21ecd2e101de4a021eac085242a13d4a67841d01de24821e9d4cf072506b6049811503ce167c20783ab253607b406184f503590ba60f381ed03c2024c01983d281b70f54174895d01b625e2174c2e9062e2e121eacba705d226e21e9c5b704560ecc90a964519850f3644f923281270ae4143801505720a1c1e68f9b01250f3613e82c500de0a9c160833325ed0f26872904f06d24552027c46b009d0f16234804e80eb01d402743b9894e013a1dac4b3009d0e9e233804e87431194027439f88e2013a1c6c543009d0e2622f804e870f1174027438588b6013a1c1c459009d0dee22b804e86f31154027437588a6013a1b9c451009d0dc6227804e86db11cc027436588de013a1b0c38b2af10c462a9831083a71adc0e940578c66015a1a9c4650cb5097e0de872082df058c0b740db861e036a050d211014107062fb81c080af015c6c6825e869b1dfc41543438ede34fa19ec463009d0cce22283f9061a0d3a198d3db0249090619882411f960d7c7f6424186c20902198cfc71fc50cbe2a4804e865b0634092854f08650cae031847c862b006c2aa91fc80e701cc027430ba7460e52184d03b2242071c7b841b99b2e06e2181c1191e450c0609284950de90bfe31c82ed809a1132174c32305d108ce02787210732026c11942e9864e0c3c62542e7811a021c00f42e583f206e400d42e18c8e18ec09242db8466013a16bc1ef003620ec44b42d3817e04ba0e1c1c3009d0b1e252804e856f21646b542b1853619a2151c4311a7a0a8c83686e321650a8e36b82a2855f0bb42f7906c8547423483586dd090634f2150d35712e21982149c00d1a290a26042924e8507131c28141b7809e06dc45b8e1084f723e491142778c2a48aa126cd4f0e2232c2110c221136907f64678c28833f0b041b3837d02b506764dd876f133d06660cc84d11126290a0ccc4bb13e102ce059893480ef01dc027418d833e013a0aac44706cd04d626784831f6d0496230804e816f1094027409f87223d12027c09f180e04945ac804f1a5633c40fe8d1c813f013c695812516b233c40cc809f18b204d43de409f809e34ac6788199013e269c0928b59031a50b45708155055246b41d483df236e02da0aac8b90fb6207c6f295b309120d8c66341359a3a027c4d3818d285a2b840278d2b033210ba092c04f1a5633c40cc809f134e0634a028c591a3a12f46038415049902de40e83431929027e04f8ae1009e34ac678819907de347405b819d06460c7413b409f809e34ac6788199031a167c04f8b59257a473c62c83131a3a522c2cb8c0705260f8c385840f27a6331c12682f5073e348cafe8c94813f027c678404f99e2013c0c681250ed21dfc6948155134e0ca468e8e4b278256fc1f58c0715c2164462c41259a3a04d44d381251ae2013a09ad60d009f33c40278c071a3a1a142cb8b59031a0fb471b8d291c5a158462c849f15c1013e1448ae1050604d43b4804e826b06341448ae104f634a47168c5919e22d6435a92890d821bd466393611a4a18dc3338135046e3252141c28316b10a265ac818d285a0a0e1418cf084f7347413d84ad134d09ee6788779009f013c13d82891a5109ee0c685b507ba1dfc1508a4904f633c41f6881f0f8a102a150c18d280603cc71d8d1c851333c41f68d1d0d4a301c33e83d3000e2ed411b949c816f0f3c67587cf103e1edc3e688b5016e04346638ddd0ace416c4968e8f1666006c6e88c2a8507027c4d342098ede3fe20fec801198d06de26e846708e6) (ReplayFast.packedGroup 6 0x2b621e869301d606f425a40a5ac1a0aea04fc3a71e95016e02d809f04d616dc2cf828d02de4a6c20780c90186347c132409f80b6014c175828680b7016c052809e80b7027c02480cf013e01240bd816907c240b400d839701aa031c661859100b6365c0348109015a038c7e8905305ba256413a8f4481c7256c07141098332418a06ac39700b6027c024817b07c240b42cf801b03fe05f415e80d518d2418c71f8f43014e074428d40cf97c609ea04fc01b013e033c039810d00b60e443908f44819f027c086811d003604241c882c500e23d14303953f230e017411485bd05b1027e04f801b0732097c831409f823a027c09480cf12c905f647592670fc1033e057827f02fa033c229417d872257243f94129813e01bc911409f823a027c0668244813f006c143805b013e256c094411d823a0d3c94d91650f2e0af409b859f0036496411293f902fa0e6412f8eeb210504761a7879700b6006c1278f430732097c08e8f9c869f1e5c143824f003604246c342bd8b3e16dc15e428b8732110a112d02d07620ea42db859f1b264a6c1008dad044a227202dc05b00ba0a2ca9f929a80b716dc8c0822b00b60ea4aa3431986320d3c1a8842711510ed609184950de20a8a1c4c6f1055e0b0a15fc2bf07420dc48a242bfa26e0e0c89640d1876a0afa027c0d1009e0e248444465a1263d4402790ac88c741ec7a2804f20ed118665f877919c9117e128832688bb024422dcf47070a422217bc19505ed11661d38f4e88ab1b74366845488af109436e86cd21f20e9c7b34455a1f20dc487e41cf839e2b5a229c3992be9114621f8f75070a0db488f92cf225110ce2198f47089f0e847a6443386da10ca221c443074e0e847b8444188823d12222d077090a3e72221cf6b06da444a220c3a720ed10fe7ba83a7223110ce1d3908c885f167c43944259e9e423c1bc909c88373d5484b8379214910667b983a722290c9e193912f070a3dea193c3a7064d10564b582e4826b133c243813488274f4c12d844c881b3bec7c6440186da45221fad0972162013c7aa4343868633ea1f8c3a71ea90f9e84b91fd12c242e41b9c36d1ea90d5684b8371214907ce0f98ad88693425c1d090b8866b4f744b0812e8373048c0dc433187ce43d41d38f6284130cd4104431b86364234191c37121350c6e1d0838321110c166ad831b05850b8e19982e306aa0c141a4431d83520a9a18dc41f0bd608d4883430f9f4a39a217fc6d107390bee48c83f685ef0e3403981d68503019c17f42698dba09a20fec847148503f607e8eea8233252c140831b180102b60fe8119015a0e5caaf4273a0f20e147a241fd815a0662094c1af02522e641be8b8e82533fdc0944119821a02b404d40db90220c8c1878c4c815b0ae404480ad01b604640fe93b12752043413995310d720cc2139cc0325d907f61398876823309cc43b810d21520224086811903fa53ec01a80890675036e139808905ee3e5c06d91c52b8e063206dc08904e60c7417b8f9706e6036c15482fb07fe1e040138f2086e712540c686110cc50bde06d8273021a537c198837305ee4e4a1b9c10d063a036c1548f9926450cc67cc82fc84e709cc08680530072495a139c053021a19d401783f083fb07f41b2837b1fe107f67f783831fe503467a483731e8d00260048e8e812f3df41b88f868113034415c8553012e022402980ad04e6043433a8053030238b40fe823924ad0ca67a683831e910c9e1b88f8484e704340c095670ce909769b091b281a3025c12e8053011208dc086818101a219d212ec10d0572154c74780530aaa02b412e8329195e35346728b032c2e2dca12ec3b51a2908b614f8e2b0661025e1168553012e2044139825c850355fc5d442739c5a3c045d44097811208b408685531d1e0c8c03a8097061e0c9c0568f4503ca097479b82731c5a3452139d38b0d41025e14082731e9a4f2c7a04089821a02240298033012e53ec069920e87e3034c04b43ef81960c8c77b4313a12642841ba90b4845b0434116408985720c4c086855300a6023c0449393064316cc18b92e126b90c5e9ad923c8627154c2aa81e3062e0c4c029808f0b66310c19086c7260248fc24b857b038a533c1f743138aaa154c18b8e2d00a607f411b8693038a0c4a18bc3171d42068a1f7c69307de3eaa189c0fd1f55093e8e7962b239e31348e7830f102104862a991bc815b093c09091cf1c5e02b40d1c7350e0e008c18981aa8243093c08691cf01b602b474783f12526068c8c385b71796023c11e8e8b07de1a4c09043179dfe313418b8d1487e3141c19040db821a2e2c06d424f841a473c12743ef84a20ca477b43218e6a008c0d5832903050c7618e8323064e0c6c5ff431d863a0c841948b7a863b1f4c5d3425d821a3a3c39a802303560c8c12e41fd821a3a3c39a802303560c740fe422d858a0a1c18d822c87cf0e7c19e8f5e87cb0a4405b83f687b707b40f184ae87970f2c6e043d98c7e125452f844c87ab575c94543d38caa0f4c88d851122490f4e28684e2838f3d1483d81c720350f162418f1c875b16bc46a43a5935e1a144b943a392aa0ee45b0438787723332188d3c52ac50ba6342821284930f741ed8aa4827b0e941d183ad027a0f920f3c3fb04f906b60c5839d027a0d9a0b3c6ff0c7905861978d0281cb17a412440df82c2)) (q (ReplayFast.packedGroup 6 0x11e0028787060a47340124045800a356c161878725f20fda003c0050f0e00146ad811a800b09f415c8287000e005415c8287008a00141388f9a800b012c14280450d6e00147d380470ec100160028045057205fc143400585720a1c002800700c6016477380eb1d4d018e02283ff0d6e569439688a105720a1c00280070aa2130c3b480ed0e7a081c05c809100c601f40e9814b078601940bb89150ae2033203ec65f071218540e140638aa205e4a30404580960a14153804500b20bec1094045854e06a400382b9050e0014a5481731b5601f4b07821507520eac06480c30b420274031942f0089018e15c8287000a001c0f280630ec6007c2638914813b001c15c8287000a52a40b98dab00fa0244b078417042a0eac0618103013a3d742a88063070a02b445b90e880fb0e4c133807c808b0a241e6400788220f44022800700360bfc0ac400787ee0114025828508220f4404184090816207c8ba82b9050e001400385a10b7607fc39e84c30b0a11e435a94b3172208640824007882201141e880830812102c40f87cf05720a1c02c80071ace19dc057812f091a4d2c21883f6808b0f44208804b050a020c3b4818b06ce011410d81ad103a45bc16080d50d6a4a24a91945501ba1cb43058b06808b01143b4804b050a0c7436080450ed2012c14292890106062c1b3839d1b4e1f744078193054e012c14286b50e460e741b38083058206d41c6855d023e0b7c825404586ce020c3b4804b050a1adcb01804481271bdc096812f264a0c02025c751004b1e0c01280930586020c1fb85970316009413e83d10822236c025840b103a207c45a91750e9a19dc379869928fe0a12049c3f704fa104446d804b07a2468c389402585720a1c00a878311b6009416185eb083e09f4883831f042500960ad82b9050e00540128f9b263a05ec04981e711b61e0c041827d06320fdc28f859727c612ac2438fb4804b0ae446d8287002a009439183f70426482445388b502b2379414241598106062a012c2b9050e00543c1815b0b72056446d802504f9056615c82870d720564a31402585720a1c00a8025091a01fcb1d402585720a1c04880250aa20fd40b7c0eb2679009615c8287012200548fe83f508364a5c8e5816f071e0a9c21e8693004a0c1c1e4835c82df0ae414380910836112c1fa8001087e105c087823d0e521f5400f85a308f214720adc2b911b61e0c143801505921cd4886815b02de05ee15c82871f360b8a0b7c2b9050e02447ca83a706da0e1489f9151228e05a645b800f2679056e16482b9050e1cd400a85eb083e42f2025c0830095050607583b6814b488c0f18dee8107029404140eb806a03aa046c08d01d504f61b88f3e82530c0c79d411d858e03444dc41138dda0822084cf610dda0acc11740ff8c2246ca075c03b025d03561f9921a819f1cd41108022819b05dc2a881f128c2044c177409d83de50bc20e4053a25244641ba911e809710a4215839a808b06d4216855d088e4082002c0050b7e1ad402285f10d76455c07a844c808b014c0028557008a0ddc0818410808b035402980a5000a012c06680cf031609f4944876904aa0274022838f05fe0d9a022c5bf019e13ec02580cd000a014c35a86f10aae4f6c1fb865d028204d4075841913561a1402290d507f103ae9a6812301c1014e0528005019e062c13e92890ed20fec029823f00b1014e002804b019a033c3b1827d0b7e13ec19983fb01d60ecca3c918f051256bc44f856b00a6533a075c559008a0e5c87540d58096033406792890ed216fc27d827d04aa0014052867701d60ccc1fd80d50956161c2c9918f027903ae02581b10199033e02580cd0d6a001406780ff03fe0f8407587e5071103ae35a85bf2a761cdc0bf80eb1cb21aea07fc04b019e1d9404ec769013903ae15a92cd2675035602c840907f6001a067c04b000a1d74ad493610d2a5152066c04b000a05fc13e82130d2610f4153830720e102b6097824b0919024e048809280a7463c2b6856903c2001405281bb025a018c02985e90d6a53d2029c38f048e012e00a80050ab202940da842d204201160e58366800b012c022805300b20aec06780d504fa029400280cd07a20d9c0568d99231e1da4464404b808a014c02c80d504fa029415380cd037a069c2af86b50096084c1f2830721e9033600283d10576033c12180cd0cee1a246e583f70b2e03acaf7874f0ed21c2c6da81c10ae903ae00283d111661e7420587690d810336066824307a20f842dd823705aa38641dd82ad0d7e372c3b4876708161abc40f85fd22ea3b6c38593e12a36161c10c40d584fa16eca4f8769008a0aeca29805300b202942048255057602b4067c3770faa1042056c40b042603fc40f40538b760294148805301d609f42048e23015a377c3e7881f01d60f7471184070ed21b0418e405386ce0aec00a85bb04fa084c1fb891900a61a92056c769293d014e3b4949f054d01160ad8291015a0d9c0fa8393019e04542b28593015a0d9c0678115087a033402295e705d20fda022c0ad06ce033c08a80cd04fa10f4456880b00a601141094053868e0b02022c0a5015a0d9c0fa8393019e045406480c31d5e4f7413e840907ae02440298271082e1a4c21e850707ca22b440588a71da23dec822834528120112067c05902b609f4148892f0581) (q (ReplayFast.packedGroup 6 0x2baa05ac12d025600bc057867709ce036447281db03423bdc0a980b4834332740d08d2c83b7165c0ed80b716ce054c77b824d07a20fb448188d118f9054e1d090b4816b33cc64381530169076e2cb848b107e22bc809874c83470004089807b029e1bb406186e9024206f40d18192834f0e0c82041a38ab619dc021831b1c5605fc0cb805f00c23b240a481a309260efc38341a3898e00cc00f41978cee010c09680f5092605d426382ab1d91064e090814f0dd2030c376831b0326065c71583bf05fa1c1a0cbc31b037a112c803843283270004089807b029e1bb433b804302420c6c026814f0dda0484089831b00ce000403d8105018619dc02181971d1e124c6e68023037a068c80e81930745068e1d082232045065e18d822b02ee0ff406781a320d60e848324177809a4d1a090c14f0186044c8f493250e3e04840818181019d053e0a78121000d053e0a78fd91e260c6a0a7cfd9029e17aa0bac06705d9053e789811300f619dc00080070242047c0218175025a017c022815b0206006c11b8187029e400c1d08ffc829f053c16384c082eb03d4176415b80c2017c0228099009a4daa089d1e70226056c7898639007d056e8f382088227479c08941558dda070c03291e8824303ac95d4109806608dc04c40df9f7a0e847e1408f822a031c27e407da69a13540964065818e02e201fc06503cd005e022803f011e06bc21a84f9002d01160688209053600fe068803f022a01147d4403f807e034408a805d00c22e8c2b5807d01760cea01fc11501a2011401a80df29e2045406880450212076c01f4109806a4e3205dc6690a6218dc08a80c3099102a605d863901a23c4c30888ed0cce0e3c0ad812102aa02b40fc81f70ae2030c37581750a523abc08e8109015235bc48684030695056e8c680bb8c22045406881970a5618dc05d8667071e08dc3d140bb81a204540ba81970a5a076c025860f034d00fe0cb8ba2802f05640ad84c301a2045405d81770002005c01f41f18d263bdc23241e181a202b40f0811b03e2034413b820883e3046c8f480d1015a070c0f0c6ed106501a60f0837b00d1079e84583712131078688d837122210016209800483bf10bc00241d387aa00120e8c3210009073618b80048243048400241cb862a00120e0c34d000906ee19680048363498c00241af84b6001201fc03f000906b691e80048337066c002414d829a00120d4c35b0009069e2758004833f0cfc002419789ea0012024c0490009057e0af80048317077c002418991de00120bec7e3000905ee717800482f3462c00241739c5a00120adc2f50009015602a800482b345dc0024155a83600120a5d2bf0009050ea00800482735104002411fa85a001208ed2810009046e9478004822b16c400241058b960012081c54f000903562aa800481a3154c00240cd8b660012063c59d0009030e3bf8004817b16dc00240ad8bae001204ec5d50009020e2e8800480fb173c002407b8b9a0012036c59f000901a619e910e808b0014022806921323a2c19a8371211501a602280051d160cd4032c37b067a4222022c00501160244032934d0c72175c27a804528821bac33392810cd603bc10e4045808a01960028e8b066a0822029c269039900a601483a707423e42014d13b06da3df2012c0eb0249006634b8028802b0014032942d022a00541f1954700a609b400283e30b3e085c39993db05c10056002942d022a00940328053008e0e44034806d003201f41f1859103fe006c00a89a104650056747801500f60f4a03ec00507c6167c207800500a650b408a807d001e01b40348eb904de153c2be407d800a120403280530032132c09b826d000a16c432286470a690196002805307c60aa40ff807d1c5a0194455873f0e0a0f1c17982f1009e1ed424d4065800a020c0298261047250b408a83e30b22167c04e840f000a16c48ee8064813b0014041807d00a6098411c942d022a0f8c2a780ad0d260f04063818927fd020e0029165000a014c03e80830b2250b408a81b504c2167c063809d01734854002409d813a02b61318bad051e08ec5d586f0813b133419c870927f2050a041c0051c5a1cd203ec05304c6098411c8005285a04541ca883b012a3c4c8f3844280f704e4733406584de14ba029c005285a04541ca883b00a6479c2204063a516001202cd46b0009014e002942d022a026c0028239009e50b408a83e30552167caca809505fa0be4030840f000a0064a168115134220ec1ca83ff00f61b148be80271e26014a027d4730009011e39081ae804b00141f19436802b3a3c0da873507a5001e068811d135d001600a8007037a00140cf839509ad00560028787000a00540238d5b0649005602382b9050e514c012400786ce001c0028d5b05860054106841f0bd61e1c88391530da6453a00ac2b9050e005400285eb083e356c0278005058608d43638024800f001c002863b1e25013e3c39106800f013c0128611000a0ae414380070cc218d42f88091053a01642ae8155010610b40da84112071016600287871ed1013e0028668808b02443344007800e011414c82c4808b0114305805900c6013c0124063800a065c031404f80b2013c0028e0d0179018e0028e990462009202cc2b9050e01141058005041e0b0a027c0450572587c143404b809e3d2c84c83792115) (ReplayFast.packedGroup 6 0x3f61d0837101aa034402180fd058e121405b810f010a02446a681130212067c7e081230359044e9a692e10de9043e021842301a204b4087807d00ce11341808fd8821f108c09288330846010c092810d8dce053207ec04307420e9c1b8842301a2043409680fd00fa3d22086c04301a20434087805f1d523f62087c3a106450436021809101a201f4084d345029903f67b283011f261b9469e40fb80da027207bc07b000204b407d8639252e13540688175003607fc0c380f681f7050407d837108b503ee0a0845b01f30e9c7a440e981b21b5c36e82af1eca0e1496190fa80a7014c07482af025a125419a812481d3014c365808b1e2618e40a0845680a725840748e5701f20afc157806125c203ec02986df01e903ee03d80010c3903e636582b081eb43fc372805281d3258407482af0dba1b6c36b8e9521ee014c749837100f643ec076c0610c3a4b82074c6cb01163c4c31c845481cb011c7a240d988b2036206ec3430772067206cd1e7211d02e600d80af81aa034425c40ab820a05e204bc097074e0e148984045819a011402a8334814302849a58044814f029c1cf837b1f11029e7c7838522850286022812f0172031c9ee4045841200fc022809f8c723c4a022c209015a1bac3b48139007e01f403280b9014e161c03695d701f6027c00d804501520b4c232812f03e202841bb80af20a2006204fc0ad0dd602e4aeb80dd01f6089c03680650ed204e404f832f16ce2bcc6a785af02c203a40e4830e813f02ac04f908a815702b4375918d0361029e056918d0dd604540328dd70c1a1c64380852f0d2602a400d82110172575c09782990371022e31a8f12810301bc1b6850480a3011c145404d89060e8487f401380c20c6a002c013025a04ac24d8061005e00140268611054100169a88004809b004c24d812d00c2041424e812b014e00bc00f93850086013406c80510036034404881e3089a533c0724051825a04ac017849b00c206f404c82af052e08dc657815d03b5013602182af0026126c0968061020a127409580a7005e007c99481df01164fe465781e925ea04dc0b5801b04a20a5c3018ce51b360df4120911721ae3b7c8934013802601340b7808101fe022c07780510026010c05584ed0862115469e40ab80a2004c0218e390849004e07a807b0002004c0878492807306cc00d40138102014407780f500f6010c000857f1b9a0a040ba85e90072004c21b808b01b20ed4097408b820a01ec3c093e5081d00e603d80010afe0a0407a80ef003e00e407580430545020607a810500f60004040857b0afe04ec27484c5092d02069e9805101f203bc07a810500f6010c00080810062077409181e9003e0a5424982a3003603fc10f85350ab6252404584310266115482483712085022e69e8caf02ba04d2040d3d301de03d40978d97006e007c06c820302d6058c249855b024a03fc093405181de03d403d804300020ebc035801f00a2020404593d30276124c0928f1308ae02ac06a816512ee117a055d3d3020a04ec09280ff0a6a156c4a493d1107609ca045c04301ea0204035805101de007c1d7807b0002022c8f380a5024a19a411b829905ad02960ba84490926131c2ad408b8086020403581bd01a203540f78435036e022c14c86688117047c02182af024a34f47158b031a9a055c05b808b06da3d1a045c10d1ef244e486d869121ed020609191e705620a8a035c013123d014607a83af01f203bc03d804300020a5400f813f092601440358669267a08dc22b91b1064e140c128406b824a4f6c0d780d5036901469de804da3ce0c6a021c14f0057044c376802b0016040c8f4831a80171bb4015831b0086002c74092ba8057010c00581130a4601ac0159341257500ae089807b001601ac5bb8ec90086148c2ad9299000200ac0a48e81032e007c09b828302120202015c113001601ac5bb8ec90086148c3238a5d01861bb4015830b00524024ab68652808719dc02186ed0016044c03d800103c203540f181e523d204947159299053e55b42108493025a38ca005c113029e1bb43748121009a006c00580510636078406a808b014a017c764823701fa0032052d0a90635022e34984e712ee00cc02f8237261101460a78113009a006c0f0800b02421bb409280511c5600240f5829f2ada25940c080d3006e495c0e8405183c21bb40928e2b018607bc028838f0e6a00a443f865280a3078437680c30e6a00a41258181044100360a990928017044c026801b01aa053c0f086770086030c000800b014a05fc144844d1d9225dc0a4820b03da07a40458403127e0f7c15b400b8226013400d80d5029e078409086e901861bb409281ed03d20244045815b0626002c77b82d106b21cd419b800c80170784061873503d207b406a86e90dda041403d800b127e00360458091010a4c441688bad299619241d9805101da099a005c08503c205b41e0811f083a40ac00680ab001655f20adc08b012207a406a86770086030c309929d0d26139c38c82cd07be4de41ed8f9b0352100a026c193029e1da4089807b0dda030c09081a3009a0c6a05ad0f7070643ca026c1030cee010c29b80010a42147423a8479089601342248def025604b40ad80af05ce02d408f8bad07821c2c0d0836b0b2e1d1c457883f091602dc57941dba0fa0e8483b41a186d6)))) (q (q (ReplayFast.packedGroup 6 0x25402e8098807f479c046402b887600fc01580ea807f00fc015808d870a0dc47a3403f8012017c02280130c22023421b402ba3ce10ec004805f005600fc18d402b8876126c004805f008a004c21d802b01430a6c18d402b8012017c0bc8001008a02ac0ee80c709ca1614015934b09221bc204bc0c3031502160bc805e808f09c4023808500e204c2048c077008a026a03bc00300ed01d63b480af068602fc03a80a10122050c07980970d6a36d42908056812f0d0c0578769012202fca2a87530c16380414d866681231da41a18097031501d605783430ed235c40688343015e025c05f80e1003626bc0398173287e00449828d6d267a1ad4ac08075012217640998611016103464d780bf015e0d0c3b480ad01a2019c8fb810481a302fc94b8769015e0d0c6b88097003601cc08293290a4204cc09440bf868602bc3b495228173070c25c818c815f34f43bc8cfa812f1da404b40a98c26059a04bc0030159023e0018044811703fc04592fa8007000c0048006811305140ec4069838e0e3402281bd0112071c4b081c7008a06f40348061106a1c72044c0891d1d00c60cd803111ea56549a3401591ca0052044c103011d017e2ad8044807f1bac0bc40338ab6148c9ee8124805f002400d40179f3a41f41a9907680172bcc6818c171a5a24646354009a3ce00fc00b8033008a0024017800b06760a6c025400b808a02240e1805f0be617a431f800b04f2037c1b2833d1f7d002e4a7800b0de902260be934d09aa011406e83f5008603647cb89af11220e7c07c403f8066479c01f93b1008a42a40e1403fa3ce00fc019c003002e00cc06a89b30152025c0798089133d02a606180ce8113015c0f6835501ee15da019c089012e0354017803312c2060204bc017005e025c030812f001206f405c4097805e005c45b80a9012e04ba054c01725c23a3c2268643038202a401780af001610c40b840af802e4b8445b86f48153005c06a802f037a14cc0978009017100be0548003002e002405f80af015206f40e580d1005e015a068d257039902fe057801700fa22dc00480d2815f02fc0548017015e10cc0308096817f0c6c05480d527b902a6054802f002e011400480d3038a0742054c0a90096220c0c640a9802e01140048065808a034c22688b70bd24b4c0e181c5005e074200bd1e701a2019400b81c280cb02a406880ad00ca034402280170d2611947758f610302047419880bf05320fba032c0d100c90416061928881fb010c08640f9890e0f1205cc0b9086622dc26a8433019a034c7cb89af0862010c373819f093903de05b89ae81eb451c1c28f9481d70ca41c2836d213503a613b831a81cf0f7434340e59efe0db489e40938126069c81f40b58dbe1b6c07a4099a03e0e0c811407580ea0e141d3903e81270e841b890468123033424b40778026156a03ac13d1e79004e00980d500ea01da042c39901c901de06a8013013601dc7a3844f00ee0354009809b2762015a03ac06b00ea24d203bc01301aa006c03580d50026026c6b6801309ca13cc0bc81050002024c03b8179002602444d780d501360214081800b01b2121c78d4091802613942798179020a000404980d5013602441c18f4d11060602049c0c703fe48cc7848585007649aa048c4e5018e35b47a484931f2e01de01d8076810b004c003407580ea27c203bc4e5018e4d6c2c2406b80ee01cc4b24033a0ce0dc4832402d825a04ac030915a804b00cc8174013a3ce00b40bc80d5004a01ac091809900c2004c60186688027004c04c406b82f2010c081812d00ae01f424a8052804b00b408180c9005e009403e80578212116a012c1790086003c0358103004a0f64029c6f1000900b606a891d205d00a605a8371074243ea001c0d101aa000c0168029028201f4042805303c602449d488a50046024c2bb80571ec2425a02bc1c10ca6039c8739035221e434418683690a22015a073c37f19b6128c87985112061024e9e4863501f1014e068805300510216068802900fa03540a0800308ba19a2014c0d5066a00a404280d101260c6c04bd2e1009a044a049c0290006034404980970246039c05a82bf0dba34f42438fbf07063eea073c0d10052024c1da809781a200a4042831b25c200140e940939fb2017c18d4029805a000c06a80d1025a08b40498097024a00a403392e1089a190c00292fa812f034406a8003005a024c116812d01d6511c04b80e90bd24f64ab68bcc812708b404980c327b600a639a8125005238ac1ab8652812f03ac21c405380fa03540a0800308b500b607380d5066a07b409680d1005a19a40928067092a0334002844d1fb2190c07480290ebe060a016c0e701aa0cd40f6812d071e025c092849504b20334002805301f600b204bc0e701aa0cd40f680d100fa022c12e8f13012e3f6407b805325f6060a073c0d5066a07b400180d101ce01f422d40f98e4607040d540e7825a04940498495009b010c378402d81a20a4a001c0d101aa03f400183a106e2426c026837101fa034406a800301f2078c80f81ed03d206f4073860d1ffe4284016907881cf07b4048866726be18ec66680e706c60d7c86e40e78c3e434a026c0d101aa03f4001837109064272001c3a100fa38ac14492e1089a1bc415785f30bd234f4073804d090602dc86f8003229904261d383711e91) (ReplayFast.packedGroup 6 0x1ae4a40801d001a1ae40b98101020e000c01a8019029a4a5c00f800e8033001408c8009004a006c03d81810032239406b4003800a007400681070202002401286b902e606744d78029073200ac0a68f55252e000a015c005001a01ec37688e501ae01042184029800a002400d801d004e00340b9819d004a004c720802900f600048fe828105b500a60048451004b001404d401d801a0074056802180864cb200ec005001a1ae40668009015a1bb400e804f01ae549c154811d004200140048055030a0b9200ec0090332013c004801d019a02b4376801b0ed2003435c80550362138496784308043265c1cc401da39e0036006817b000a0374004801b003a00840128b8d17520dbc5de401d804a0084006801d01b60ee467d83d118c600141c5831110e2207c40e81fb07d6249c6968d3f1b6206240d28e8e8043003402d8a8f004a01c4015800d003a036c02d8ad9028e21c41c588210f922bac2cb91230e1600840c7836103ae051426c815915e50086014802b004200dc016402b800a003400e802501b6016c7478ad9160a030412b4029801a016c0148ad90052004c29b802500122ea46818a4300e20f7452181990d0d00a60098025001200a41e7802b13e22e345e084b70f6d00ae01480250012006c1e780130a6e01c41c58687022100a6006802501b60014004809b00b62a3c8d489ce804f00140714025800a003401782010012026c0008021004e004c03b807b00ba0092013c005004e002404d800d00b600cc01b8e8f00560e3403580291f0100de0028009013600d40cc80bb259e118a01ac009072d00ce013802d800a002404d839703320c24034836d1edd00a600289af02aa01942064027800a003401380090136016c05e83970332118c00480550829009e00280090136004c03b8523004b0e5c0cc93db05b50086002800901360e5c0cc8450803b001400480c32bbe026c046800f0a4a01da006c01d00190046002804704a500360088013001a4f6c21940118022003405686eb23ce070a008c011003b00749e4401f800a0372008c00d002210cc00993da8023003406681c30022015421a4011800a004408e401d801a03342f486b1003a007c224807700aa02e200fc18d037601da00ec005019a18dc31c8497093649f42bd801106564cf403b804a80330014009869304be43b47ae80cb00e23baa006c0050012026a005c005135200ec47f400580320034000800b003a0b9c1018045008601ec01080ed000a4634378401d80320034000804500f6008401a820501de11e4076849c80330084022808f003207fc0368001025e04b405180c900ce029400f4019803200840968495008a0074031804300a5007609680190042125409791e7008a023c063807b0ab600cc00783010a4236d40134019804204b40008045003a0a0403d8018803b008403e812d00ce0114081812f011e0ebc00e80388033023c010807d025a019c022809f23ee040c31c92970c2204bc8f3800f0052110400c82ab077a3c1c96e83c08043479c18d802d0536002e0058669004200dc00680250246300a012c037011e009201bc021005b479c02b402180020114005866900ee00d40478639005a199c03384950c1603bc24786f300f6261c140801f0042077401b80388017011401f800b00f6000403b91e7011e0c6c016851903ba124a01fd1e7086500d6022808f022a02ac02f4019811e011400c81790ab6045407d80a309d90066096800d8016020400686f30c6a4f2414d800a801b002c040808f00fe00a43738035028609dc0cf8075001a0a74794812308890036040800b0c16199c31c80fc8017023c00d800b0032020437b86f5007e184c056806125c21ae431f8495028603c40af81050d26139c0958403059e031403c400b81021bdc37a800b00de0184970814304ee0032037c0810dee0c4c0bc82768017020437b80ad0016004c13b831b011e020404286f48017002c00cc08102f203a437b400b815a4ca404086f5010e041402c92e10a32050c31f86b90dee14dc047807f005201bc00c942b175a09240f986870015006677b80191d2e3fac1524085892a00b2040c1790102023c00d80ad00fe00a4037855b022a03ec29b81cf01ce3532040c07f058e01d203fc0ad001e01fc0478523010901fe0bc896106a9003e007807f23ce46341a4407fa3ce0d5201ac0350089003e1b9808d2052000c7c9800f0c7618e431b8f5b08363e2407a91fd0a220da4009827111f5003e0018f931e26003c7c4807f07e23dfa007c43b0056022c20d40038102000c1d3909680070e1404680032052205499e91fd0036003c0a181bf116e405a040c3a7011a000c072801b27a60202046c0a707ea01fc0468365073e3e4a046c0a707ea01fc2008f8e8117050c8fe407fa3fa050c0b4405d8a4605da014c76902f2017c3b4804502be00a4022805d00521da408a80fb00fe345c56c8cbf1a060eb45aa407f87021fa2014c3350ed202b43b4811500521d7c08287690116006c230873b2bba02d2014c7690332045439685210a4a00a403f822f0d52455a03fc07f0dee185c6e54029a5261da400d808b0052024c2028cbf03222d5202ec00303f900fe33780a8806b000c91b402b80563a3c21d8035001200fc0508090806b10ec01f934b001200ac01a959501c210dc08580230a22)) (q (ReplayFast.packedGroup 4 0x752001c003077233ea001c0090036003c08d83e90702000c0a580c300da02b47868011077201d2008c3e7002602dc2704003819a00141c0800f02360fa4004800300da027404187690a6e01cc0088d4f07a20764481814516ce012401883951e890046066807300da020c29b809d0ed20e041f483cb019a01cc03680830a6e02743b483b9193a0f44044804880070014007811b01ba01cc1c083e900060044009832f1c460f2c5758abf022e08dc552401395e637cc69640119a9e388c582400f800a03340048e8f001a1cd4648880700460f441c08195001e030429e8dd90b36353c61480c700aa027429b82f70ed20b2c3e3862b1961003e00280cd1d1e00240068807070201b404e87690bc620843e482f6801b002404b400b800a264c0c889548007003435c9481000a003400182a90012006c00e80130202041c00780250022005437689970015005600686b9019a0d0404e4011801a01b400a400f801a1ae401086f480170e64008400380120e5c00280030012003c06b801b00161b2c71e8181004e005a005c0050012003400581072c09003e00686b90006013402c400b801a1ae406680092bae009404e8005001a007400480130d72126c26f80cd093a11e4001800f279e035c005804900a1003e0028f97074a010c06c4003801a) (q (ReplayFast.packedGroup 2 0x1a000c00300020e1a001c005132600060028003000200340674001819a0014001899f07a20fa400489350166002c4a181ff00da0274041814b0ed226ec000890312aa00c402e80eb019a01b4000808303fe017404e86eb0079002e002811b1366267c71181512ac61da40ce87d1015a1f2429b8f0d0016) (ReplayFast.packedGroup 0 0x1000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33819 : (runProg 6 (evenMask 217) (s33819,get4 s33819 0) p33819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h40 h60 h62 h80 h82 h88 h91 h96 h100 h102 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s33819 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3553,(R (R Z7195 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4960,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1595 93),(R (R (R Z5461 u60 60) u96 96) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2524 49),(R Z6188 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z166,Z3799,(R (R Z7440 u16 16) u80 80),Z166⟩,⟨Z1007,Z5072,Z1007,Z1007⟩,⟨Z1934,(R Z5593 u91 91),Z1934,Z1934⟩,⟨Z2750,Z6440,Z2750,Z2750⟩⟩,⟨⟨(R u103 Z342 103),(R (R (R Z4580 u60 60) u100 100) u124 124),(R Z7674 u88 88),(R u103 Z342 103)⟩,⟨(R Z1199 u88 88),Z5186,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2186,(R Z5733 u96 96),Z2186,Z2186⟩,⟨(R u113 Z2927 113),Z6654,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z505,Z4822,Z505,Z505⟩,⟨Z1419,Z5323,Z1419,Z1419⟩,⟨(R u109 Z2325 109),Z5994,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R (R Z3312 u96 96) u124 124) u126 126),Z6849,(R (R (R Z3312 u96 96) u124 124) u126 126),(R (R (R Z3312 u96 96) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z35,Z3616,(R (R Z7300 u16 16) u80 80),Z35⟩,⟨(R Z747 u16 16),Z4987,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5499,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2576 49),Z6252,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3861,(R (R Z7458 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1042,Z5097,Z1042,Z1042⟩,⟨(R u103 Z2029 103),Z5634,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2808 u39 39),(R Z6484 u88 88),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u40 Z372 40),Z4735,Z7712,(R u40 Z372 40)⟩,⟨Z1217,(R (R Z5219 u60 60) u124 124),Z1217,Z1217⟩,⟨Z2223,(R Z5768 u100 100),Z2223,Z2223⟩,⟨(R (R Z2998 u124 124) u126 126),Z6730,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z537,(R Z4858 u96 96),Z537,Z537⟩,⟨(R u29 Z1473 29),(R Z5362 u91 91),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2362 109),Z6032,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3351,(R (R Z6937 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3689,Z7356,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z926 82),(R Z5008 u96 96),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R Z1787 u39 39),(R Z5531 u91 91),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2614 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z270,(R (R Z4039 u60 60) u124 124),(R (R Z7484 u16 16) u80 80),Z270⟩,⟨(R Z1117 u18 18),Z5126,(R Z1117 u18 18),(R Z1117 u18 18)⟩,⟨(R u45 Z2095 45),(R (R Z5662 u91 91) u96 96),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u103 Z2830 103),Z6542,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u65 Z452 65),Z4761,Z7776,(R u65 Z452 65)⟩,⟨Z1317,(R Z5251 u91 91),Z1317,Z1317⟩,⟨Z2249,Z5838,Z2249,Z2249⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6780 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z568,Z4907,Z568,Z568⟩,⟨(R u93 Z1496 93),(R (R Z5400 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6068,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3424,Z7003,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R (R Z7422 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z968,Z5042,Z968,Z968⟩,⟨Z1828,(R Z5555 u102 102),Z1828,Z1828⟩,⟨(R (R Z2675 u100 100) u124 124),(R (R Z6344 u16 16) u80 80),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨Z314,(R (R Z4359 u60 60) u124 124),Z7622,Z314⟩,⟨Z1158,(R (R (R Z5154 u60 60) u100 100) u124 124),Z1158,Z1158⟩,⟨Z2159,(R (R (R Z5699 u60 60) u91 91) u124 124),Z2159,Z2159⟩,⟨Z2858,Z6576,Z2858,Z2858⟩⟩,⟨⟨Z485,(R Z4790 u102 102),Z485,Z485⟩,⟨Z1369,(R (R (R Z5282 u60 60) u102 102) u124 124),Z1369,Z1369⟩,⟨(R u45 Z2299 45),Z5954,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3259,(R Z6820 u88 88),Z3259,Z3259⟩⟩,⟨⟨Z599,Z4930,Z599,Z599⟩,⟨(R u93 Z1532 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2497 49),(R Z6122 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3465,Z7101,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3563,(R (R Z7200 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R Z693 u16 16),Z4965,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1628,(R Z5474 u102 102),Z1628,Z1628⟩,⟨(R u49 Z2530 49),Z6200,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z175,Z3818,(R (R Z7444 u16 16) u80 80),Z175⟩,⟨(R Z1011 u18 18),(R Z5077 u96 96),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z1943,(R Z5602 u96 96),Z1943,Z1943⟩,⟨Z2764,(R Z6454 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u103 Z346 103),(R (R (R Z4612 u60 60) u102 102) u124 124),(R Z7684 u88 88),(R u103 Z346 103)⟩,⟨Z1204,Z5194,Z1204,Z1204⟩,⟨Z2192,(R Z5739 u96 96),Z2192,Z2192⟩,⟨Z2942,Z6664,Z2942,Z2942⟩⟩,⟨⟨Z509,(R (R Z4835 u60 60) u124 124),Z509,Z509⟩,⟨Z1427,Z5335,Z1427,Z1427⟩,⟨(R u45 Z2330 45),Z6006,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3317,Z6855,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R (R Z7306 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z772 u80 80),(R (R Z4993 u91 91) u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1734,(R (R Z5507 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u49 Z2586 49),Z6268,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R (R Z7469 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R u93 Z1070 93),(R Z5104 u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z2044 40),Z5642,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2815,Z6494,Z2815,Z2815⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4739 u91 91),Z7722,(R (R Z402 u88 88) u104 104)⟩,⟨Z1221,(R Z5225 u100 100),Z1221,Z1221⟩,⟨Z2235,(R (R (R Z5783 u60 60) u100 100) u124 124),Z2235,Z2235⟩,⟨(R Z3020 u60 60),(R Z6736 u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z545,(R Z4867 u100 100),Z545,Z545⟩,⟨(R u93 Z1484 93),(R (R (R Z5370 u60 60) u96 96) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2386 45),Z6040,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3359,(R (R Z6942 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,Z7365,(R u1 Z91 1)⟩,⟨(R u82 (R Z933 u81 81) 82),(R (R (R Z5018 u60 60) u100 100) u124 124),(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨(R u103 Z1808 103),(R Z5537 u96 96),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2626,(R (R Z6312 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z284,(R (R Z4109 u60 60) u124 124),(R Z7567 u88 88),Z284⟩,⟨(R Z1121 u18 18),(R Z5131 u91 91),(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R u109 Z2121 109),(R (R Z5673 u91 91) u102 102),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2835,Z6550,Z2835,Z2835⟩⟩,⟨⟨Z465,Z4769,Z7822,Z465⟩,⟨(R u82 Z1342 82),(R Z5257 u91 91),(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨Z2257,Z5843,Z2257,Z2257⟩,⟨(R u62 (R Z3180 u61 61) 62),(R (R Z6784 u16 16) u80 80),(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨Z575,(R Z4912 u102 102),Z575,Z575⟩,⟨Z1500,(R (R Z5409 u60 60) u124 124),Z1500,Z1500⟩,⟨(R Z2458 u16 16),Z6080,(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3434,Z7057,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,(R (R (R Z7427 u16 16) u80 80) u88 88),(R u65 Z128 65)⟩,⟨(R (R Z984 u81 81) u91 91),Z5047,(R (R Z984 u81 81) u91 91),(R (R Z984 u81 81) u91 91)⟩,⟨Z1832,Z5568,Z1832,Z1832⟩,⟨(R (R Z2679 u100 100) u124 124),Z6410,(R (R Z2679 u100 100) u124 124),(R (R Z2679 u100 100) u124 124)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4459 u60 60) u124 124),(R Z7634 u88 88),(R Z323 u39 39)⟩,⟨Z1170,(R Z5160 u102 102),Z1170,Z1170⟩,⟨Z2166,(R (R (R Z5706 u60 60) u91 91) u124 124),Z2166,Z2166⟩,⟨Z2868,Z6584,Z2868,Z2868⟩⟩,⟨⟨Z491,(R Z4802 u96 96),Z491,Z491⟩,⟨Z1380,Z5298,Z1380,Z1380⟩,⟨(R u109 Z2313 109),Z5964,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3264,(R Z6828 u88 88),Z3264,Z3264⟩⟩,⟨⟨Z606,Z4936,Z606,Z606⟩,⟨(R u29 Z1554 29),(R (R Z5445 u91 91) u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),Z6136,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3501,(R Z7113 u88 88),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3581,Z7245,(R u65 Z20 65)⟩,⟨(R Z718 u80 80),Z4974,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1632 u16 16),(R (R (R Z5478 u60 60) u102 102) u124 124),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 (R u82 Z2552 82) 113),Z6216,(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩⟩,⟨⟨Z184,Z3825,(R (R Z7449 u16 16) u80 80),Z184⟩,⟨Z1023,Z5087,Z1023,Z1023⟩,⟨(R u103 Z2019 103),(R Z5610 u100 100),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2783 u102 102),(R Z6468 u88 88),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z356,(R (R Z4697 u60 60) u124 124),Z7690,Z356⟩,⟨Z1208,Z5208,Z1208,Z1208⟩,⟨Z2209,(R (R (R Z5744 u60 60) u96 96) u124 124),Z2209,Z2209⟩,⟨(R u62 Z2965 62),Z6676,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z518,(R Z4842 u91 91),Z518,Z518⟩,⟨(R (R Z1460 u91 91) u96 96),(R Z5342 u100 100),(R (R Z1460 u91 91) u96 96),(R (R Z1460 u91 91) u96 96)⟩,⟨(R u45 Z2334 45),Z6014,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3321,Z6872,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3637,(R Z7333 u88 88),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4998 u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1758,(R (R Z5521 u91 91) u96 96),Z1758,Z1758⟩,⟨(R u49 Z2590 49),Z6280,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z255,Z3878,(R (R Z7473 u16 16) u80 80),Z255⟩,⟨(R u93 Z1083 93),(R (R Z5112 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z2048 40),(R (R Z5651 u60 60) u124 124),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u103 Z2819 103),Z6510,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u1 Z408 1),Z4746,Z7739,(R u1 Z408 1)⟩,⟨(R u29 Z1261 29),(R (R Z5232 u60 60) u124 124),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2239,(R Z5803 u102 102),Z2239,Z2239⟩,⟨(R Z3046 u124 124),Z6754,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z559 u91 91),(R Z4875 u102 102),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1488 93),(R Z5377 u100 100),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2409 109),Z6052,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3382,Z6961,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3718,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u1 Z101 1)⟩,⟨Z953,(R Z5024 u102 102),Z953,Z953⟩,⟨Z1820,(R (R Z5542 u100 100) u102 102),Z1820,Z1820⟩,⟨(R Z2649 u60 60),(R (R Z6324 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z294,(R (R Z4179 u60 60) u124 124),Z7578,Z294⟩,⟨(R u82 Z1139 82),(R Z5141 u96 96),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z2136,(R Z5687 u91 91),Z2136,Z2136⟩,⟨(R u40 Z2846 40),Z6557,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z472,(R Z4775 u102 102),Z7842,Z472⟩,⟨(R u82 Z1348 82),(R Z5263 u96 96),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2272,(R (R Z5854 u60 60) u124 124),Z2272,Z2272⟩,⟨Z3211,(R (R Z6790 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z585,Z4920,Z585,Z585⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5420 u96 96),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6090,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3454,(R (R Z7071 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z158,Z3767,(R (R (R Z7431 u16 16) u80 80) u88 88),Z158⟩,⟨Z989,Z5053,Z989,Z989⟩,⟨(R u40 Z1836 40),Z5577,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2714 113),Z6424,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z331,(R (R (R Z4504 u60 60) u91 91) u124 124),(R Z7642 u88 88),Z331⟩,⟨Z1191,Z5174,Z1191,Z1191⟩,⟨Z2176,(R (R (R (R Z5714 u60 60) u96 96) u100 100) u124 124),Z2176,Z2176⟩,⟨(R (R Z2889 u88 88) u104 104),Z6596,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z497,Z4809,Z497,Z497⟩,⟨Z1384,Z5306,Z1384,Z1384⟩,⟨(R u109 Z2317 109),Z5978,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3272,Z6833,Z3272,Z3272⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4949 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5450 u91 91),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2511 113),Z6156,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3527,Z7139,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,Z7282,(R u65 Z25 65)⟩,⟨Z722,(R Z4979 u91 91),Z722,Z722⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5493,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2556 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z191 u100 100),Z3847,(R (R Z7454 u16 16) u80 80),(R Z191 u100 100)⟩,⟨(R u82 Z1030 82),(R Z5091 u96 96),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z5620 u102 102),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2787,(R Z6476 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u40 Z363 40),(R (R Z4727 u60 60) u124 124),Z7696,(R u40 Z363 40)⟩,⟨Z1212,(R Z5213 u102 102),Z1212,Z1212⟩,⟨Z2217,(R (R Z5754 u100 100) u102 102),Z2217,Z2217⟩,⟨(R (R Z2993 u124 124) u126 126),Z6712,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z525,(R (R Z4850 u96 96) u102 102),Z525,Z525⟩,⟨(R (R Z1465 u96 96) u124 124),(R (R Z5352 u91 91) u96 96),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R u45 Z2338 45),Z6022,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3333,(R (R Z6933 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3645,Z7346,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z921 82),(R (R Z5003 u96 96) u102 102),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R Z1762 u100 100),(R Z5526 u91 91),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2604 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z263,Z3882,(R (R Z7478 u16 16) u80 80),Z263⟩,⟨Z1099,(R Z5118 u102 102),Z1099,Z1099⟩,⟨(R u40 (R Z2053 u39 39) 40),(R (R Z5657 u91 91) u96 96),(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,⟨(R u103 Z2823 103),Z6524,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z440 65),Z4751,Z7755,(R u65 Z440 65)⟩,⟨(R u93 Z1299 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2243,(R (R (R Z5808 u60 60) u102 102) u124 124),Z2243,Z2243⟩,⟨(R (R Z3050 u91 91) u124 124),Z6766,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R Z563 u91 91),(R (R Z4898 u60 60) u124 124),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u93 Z1492 93),(R Z5385 u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6060,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3412,Z6987,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z113,Z3733,(R (R Z7416 u16 16) u80 80),Z113⟩,⟨Z958,Z5037,Z958,Z958⟩,⟨(R u40 Z1824 40),(R (R (R Z5548 u60 60) u100 100) u124 124),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2653 u60 60),(R (R Z6332 u16 16) u80 80),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4329 u100 100),Z7587,(R Z298 u102 102)⟩,⟨Z1149,(R (R (R Z5145 u60 60) u96 96) u124 124),Z1149,Z1149⟩,⟨Z2152,(R Z5694 u91 91),Z2152,Z2152⟩,⟨Z2853,Z6562,Z2853,Z2853⟩⟩,⟨⟨Z478,Z4785,Z478,Z478⟩,⟨Z1356,(R (R (R Z5274 u60 60) u100 100) u124 124),Z1356,Z1356⟩,⟨(R Z2291 u124 124),(R (R Z5863 u60 60) u124 124),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R Z3235 u61 61),Z6809,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨(R Z591 u16 16),Z4924,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5432 u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6106,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3460,(R (R Z7080 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z162,Z3774,(R (R Z7435 u16 16) u80 80),Z162⟩,⟨Z997,(R Z5062 u96 96),Z997,Z997⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5585 u60 60) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u62 Z2742 62),Z6432,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4556 u100 100) u102 102),(R Z7648 u88 88),(R u103 Z335 103)⟩,⟨(R Z1195 u88 88),(R (R Z5180 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2182,(R (R Z5721 u96 96) u102 102),Z2182,Z2182⟩,⟨(R u49 Z2895 49),Z6636,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z501,(R Z4815 u96 96),Z501,Z501⟩,⟨Z1414,Z5314,Z1414,Z1414⟩,⟨(R u109 Z2321 109),Z5986,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u62 Z3279 62),Z6842,(R u62 Z3279 62),(R u62 Z3279 62)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4955 u96 96),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1568 29),(R Z5457 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2516 113),(R (R Z6174 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3540,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3555,(R (R Z7196 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4961,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5464 u100 100) u102 102),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u49 Z2525 49),Z6194,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z167,Z3800,(R (R Z7441 u16 16) u80 80),Z167⟩,⟨Z1008,Z5073,Z1008,Z1008⟩,⟨(R u40 Z1936 40),(R (R (R Z5595 u60 60) u91 91) u124 124),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u62 Z2751 62),Z6444,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z343,(R Z4588 u100 100),(R Z7675 u88 88),Z343⟩,⟨Z1200,(R (R Z5187 u60 60) u124 124),Z1200,Z1200⟩,⟨Z2187,(R (R (R Z5735 u60 60) u96 96) u124 124),Z2187,Z2187⟩,⟨(R u113 Z2933 113),Z6656,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z506,(R (R Z4823 u60 60) u124 124),Z506,Z506⟩,⟨Z1421,(R (R Z5324 u60 60) u124 124),Z1421,Z1421⟩,⟨(R u109 Z2326 109),Z5996,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R (R Z3313 u96 96) u124 124) u126 126),Z6850,(R (R (R Z3313 u96 96) u124 124) u126 126),(R (R (R Z3313 u96 96) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3617,(R (R Z7301 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z748 u16 16),(R (R Z4988 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1712,(R (R Z5500 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u49 Z2577 49),Z6254,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3866,(R (R Z7459 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u29 Z1044 29),Z5098,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z2041 40),(R (R Z5635 u60 60) u124 124),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R Z2810 u39 39),(R Z6486 u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z380,Z4736,Z7714,Z380⟩,⟨Z1218,Z5221,Z1218,Z1218⟩,⟨Z2224,(R (R (R Z5771 u60 60) u100 100) u124 124),Z2224,Z2224⟩,⟨Z2999,Z6732,Z2999,Z2999⟩⟩,⟨⟨Z539,(R (R Z4859 u100 100) u102 102),Z539,Z539⟩,⟨(R u29 Z1474 29),(R (R Z5363 u96 96) u100 100),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6034,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3352,(R (R Z6939 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3690,Z7357,Z88⟩,⟨(R u82 Z927 82),(R (R (R Z5009 u60 60) u96 96) u124 124),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R Z1788 u39 39),(R (R Z5532 u96 96) u100 100),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2615 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z275,(R Z4073 u91 91),(R (R Z7485 u16 16) u80 80),Z275⟩,⟨(R Z1118 u18 18),(R (R Z5127 u91 91) u96 96),(R Z1118 u18 18),(R Z1118 u18 18)⟩,⟨(R u109 Z2110 109),(R (R (R Z5663 u91 91) u100 100) u102 102),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2831,Z6544,Z2831,Z2831⟩⟩,⟨⟨Z455,(R (R Z4765 u60 60) u124 124),Z7781,Z455⟩,⟨Z1323,(R Z5253 u91 91),Z1323,Z1323⟩,⟨Z2251,Z5839,Z2251,Z2251⟩,⟨(R u62 Z3169 62),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z569,(R Z4909 u91 91),Z569,Z569⟩,⟨(R u93 Z1497 93),(R (R Z5405 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2424 109),Z6074,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3427,Z7016,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3758,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u65 Z125 65)⟩,⟨Z969,Z5043,Z969,Z969⟩,⟨(R u40 Z1829 40),(R (R (R Z5556 u60 60) u102 102) u124 124),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2676 u124 124),(R Z6402 u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z317,(R Z4384 u100 100),Z7629,Z317⟩,⟨Z1164,(R Z5156 u100 100),Z1164,Z1164⟩,⟨Z2162,(R Z5701 u91 91),Z2162,Z2162⟩,⟨(R u40 Z2859 40),Z6578,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨Z486,Z4795,Z486,Z486⟩,⟨Z1370,(R Z5284 u102 102),Z1370,Z1370⟩,⟨(R u45 Z2305 45),Z5956,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3260,(R Z6822 u88 88),Z3260,Z3260⟩⟩,⟨⟨Z600,Z4932,Z600,Z600⟩,⟨(R u93 Z1534 93),Z5442,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2498 49),Z6128,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3467,Z7105,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3566,(R (R Z7201 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R Z694 u16 16),Z4966,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1629 u16 16),(R Z5475 u102 102),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2549 113),Z6206,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z178,Z3820,(R (R Z7446 u16 16) u80 80),Z178⟩,⟨(R u82 Z1017 82),Z5081,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1949,(R Z5603 u96 96),Z1949,Z1949⟩,⟨Z2773,(R Z6456 u88 88),Z2773,Z2773⟩⟩,⟨⟨Z347,(R (R Z4661 u60 60) u124 124),(R Z7686 u88 88),Z347⟩,⟨Z1205,(R Z5196 u91 91),Z1205,Z1205⟩,⟨Z2197,(R (R (R Z5740 u60 60) u96 96) u124 124),Z2197,Z2197⟩,⟨Z2946,Z6668,Z2946,Z2946⟩⟩,⟨⟨Z510,(R (R Z4838 u91 91) u96 96),Z510,Z510⟩,⟨Z1430,Z5336,Z1430,Z1430⟩,⟨(R u45 Z2331 45),Z6008,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3318,Z6863,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R Z7320 u88 88),(R u1 Z42 1)⟩,⟨(R Z773 u80 80),(R Z4995 u91 91),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1735,(R Z5511 u100 100),Z1735,Z1735⟩,⟨(R u49 Z2587 49),Z6270,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R (R Z7470 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R u93 Z1076 93),Z5109,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 Z2045 40),(R (R Z5644 u60 60) u124 124),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u103 Z2816 103),Z6496,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4740 u96 96),Z7727,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1224,(R Z5226 u102 102),Z1224,Z1224⟩,⟨Z2236,(R (R (R Z5787 u60 60) u100 100) u124 124),Z2236,Z2236⟩,⟨(R Z3023 u60 60),Z6742,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z547,(R Z4869 u102 102),Z547,Z547⟩,⟨(R u93 Z1485 93),(R Z5372 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2394 45),(R (R Z6042 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3372,(R (R Z6943 u16 16) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3713,Z7379,(R u1 Z92 1)⟩,⟨(R u82 (R Z934 u81 81) 82),(R Z5020 u100 100),(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨(R u103 Z1809 103),(R Z5538 u96 96),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2628,(R (R Z6314 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z285,(R (R Z4111 u60 60) u124 124),(R Z7568 u88 88),Z285⟩,⟨(R u82 Z1127 82),(R (R (R Z5135 u60 60) u91 91) u124 124),(R u82 Z1127 82),(R u82 Z1127 82)⟩,⟨(R u109 Z2122 109),(R (R Z5674 u91 91) u102 102),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2840,Z6552,Z2840,Z2840⟩⟩,⟨⟨Z466,Z4770,Z7832,Z466⟩,⟨Z1343,(R (R Z5258 u96 96) u100 100),Z1343,Z1343⟩,⟨Z2260,(R (R Z5844 u60 60) u124 124),Z2260,Z2260⟩,⟨(R u62 (R Z3181 u61 61) 62),(R (R Z6786 u16 16) u80 80),(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨Z579,Z4916,Z579,Z579⟩,⟨(R u29 Z1501 29),Z5411,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2467,Z6082,Z2467,Z2467⟩,⟨Z3437,Z7066,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u65 Z129 65)⟩,⟨(R Z985 u81 81),(R (R Z5048 u60 60) u124 124),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1833,(R (R Z5569 u60 60) u124 124),Z1833,Z1833⟩,⟨(R (R Z2680 u100 100) u124 124),Z6412,(R (R Z2680 u100 100) u124 124),(R (R Z2680 u100 100) u124 124)⟩⟩,⟨⟨Z328,(R (R Z4472 u91 91) u96 96),(R Z7636 u88 88),Z328⟩,⟨Z1172,(R (R (R Z5162 u60 60) u102 102) u124 124),Z1172,Z1172⟩,⟨Z2171,(R (R (R Z5708 u96 96) u100 100) u102 102),Z2171,Z2171⟩,⟨Z2871,Z6586,Z2871,Z2871⟩⟩,⟨⟨Z492,(R Z4803 u100 100),Z492,Z492⟩,⟨Z1381,(R (R Z5300 u60 60) u124 124),Z1381,Z1381⟩,⟨(R u109 Z2314 109),Z5968,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u62 Z3266 62),Z6829,(R u62 Z3266 62),(R u62 Z3266 62)⟩⟩,⟨⟨Z607,Z4939,Z607,Z607⟩,⟨(R u29 Z1555 29),(R Z5447 u91 91),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),Z6146,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3505,(R Z7117 u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3582,Z7248,(R u65 Z21 65)⟩,⟨(R Z719 u80 80),Z4975,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5480 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2553 113),Z6220,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z188,Z3830,(R (R Z7450 u16 16) u80 80),Z188⟩,⟨Z1024,Z5088,Z1024,Z1024⟩,⟨(R u103 Z2021 103),(R Z5613 u100 100),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2784 u102 102) u126 126),(R Z6470 u88 88),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u40 Z357 40),(R (R Z4699 u60 60) u124 124),Z7691,(R u40 Z357 40)⟩,⟨Z1209,Z5209,Z1209,Z1209⟩,⟨Z2210,(R Z5746 u96 96),Z2210,Z2210⟩,⟨(R Z2970 u60 60),Z6680,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z519,(R (R (R Z4846 u60 60) u91 91) u124 124),Z519,Z519⟩,⟨(R (R (R Z1461 u91 91) u96 96) u124 124),Z5345,(R (R (R Z1461 u91 91) u96 96) u124 124),(R (R (R Z1461 u91 91) u96 96) u124 124)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6016,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3323,Z6873,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3641,(R Z7341 u88 88),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4999 u60 60) u91 91) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5522 u91 91) u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2591 49),Z6282,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z256,Z3879,(R (R Z7474 u16 16) u80 80),Z256⟩,⟨(R u93 Z1088 93),Z5114,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u40 Z2049 40),(R (R (R Z5653 u91 91) u96 96) u100 100),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2820,Z6512,Z2820,Z2820⟩⟩,⟨⟨(R u1 Z414 1),Z4747,Z7748,(R u1 Z414 1)⟩,⟨Z1278,(R Z5237 u100 100),Z1278,Z1278⟩,⟨Z2240,(R (R (R Z5804 u60 60) u102 102) u124 124),Z2240,Z2240⟩,⟨(R (R Z3047 u91 91) u124 124),Z6755,(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨Z560,(R (R Z4886 u60 60) u124 124),Z560,Z560⟩,⟨(R u93 Z1489 93),(R Z5378 u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6054 u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3384,Z6964,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3719,(R (R Z7412 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z954,(R Z5025 u102 102),Z954,Z954⟩,⟨Z1821,(R Z5544 u100 100),Z1821,Z1821⟩,⟨(R Z2650 u60 60),(R (R Z6326 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4243 u60 60) u124 124),Z7579,(R Z295 u102 102)⟩,⟨(R u82 Z1140 82),(R Z5142 u96 96),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z2146,(R (R (R Z5690 u60 60) u91 91) u124 124),Z2146,Z2146⟩,⟨Z2847,Z6558,Z2847,Z2847⟩⟩,⟨⟨Z475,Z4777,Z7845,Z475⟩,⟨Z1349,(R Z5264 u96 96),Z1349,Z1349⟩,⟨Z2275,(R (R Z5857 u60 60) u124 124),Z2275,Z2275⟩,⟨Z3216,(R (R Z6791 u16 16) u80 80),Z3216,Z3216⟩⟩,⟨⟨(R Z586 u16 16),Z4921,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1505 29),Z5426,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2484 u80 80),Z6092,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3455,(R (R Z7075 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z159,Z3769,(R (R (R Z7432 u16 16) u80 80) u88 88),Z159⟩,⟨Z994,(R (R Z5055 u60 60) u124 124),Z994,Z994⟩,⟨(R u40 Z1837 40),(R (R Z5578 u60 60) u124 124),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2720 113),Z6426,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z332,(R (R (R Z4543 u60 60) u96 96) u124 124),(R Z7643 u88 88),Z332⟩,⟨Z1192,(R (R Z5175 u60 60) u124 124),Z1192,Z1192⟩,⟨Z2177,(R (R Z5718 u96 96) u102 102),Z2177,Z2177⟩,⟨(R (R Z2890 u88 88) u104 104),Z6600,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z498,(R (R Z4810 u60 60) u124 124),Z498,Z498⟩,⟨Z1385,(R (R Z5307 u60 60) u124 124),Z1385,Z1385⟩,⟨(R u109 Z2318 109),Z5980,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3273,Z6834,Z3273,Z3273⟩⟩,⟨⟨(R Z614 u80 80),Z4951,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1565 29),(R (R (R Z5451 u60 60) u91 91) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2512 113),Z6158,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3528,Z7152,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R (R Z7296 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z724,(R Z4980 u96 96),Z724,Z724⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5495,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 (R u82 Z2557 82) 113),Z6244,(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩⟩,⟨⟨(R Z192 u100 100),Z3850,(R (R Z7455 u16 16) u80 80),(R Z192 u100 100)⟩,⟨(R u82 Z1031 82),(R Z5092 u100 100),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z5621 u102 102),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2796,(R Z6478 u88 88),Z2796,Z2796⟩⟩,⟨⟨Z365,(R (R Z4728 u60 60) u124 124),Z7698,Z365⟩,⟨Z1213,Z5215,Z1213,Z1213⟩,⟨Z2219,(R (R Z5757 u100 100) u102 102),Z2219,Z2219⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z6716 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z531,(R Z4852 u96 96),Z531,Z531⟩,⟨(R u29 Z1468 29),(R (R Z5353 u91 91) u100 100),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6024,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3337,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,Z7347,(R u65 Z68 65)⟩,⟨(R u82 Z922 82),(R Z5005 u96 96),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1765,(R Z5527 u91 91),Z1765,Z1765⟩,⟨(R u113 Z2605 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z264,Z3883,(R (R Z7480 u16 16) u80 80),Z264⟩,⟨Z1105,Z5121,Z1105,Z1105⟩,⟨(R u40 (R Z2055 u39 39) 40),(R (R Z5658 u91 91) u96 96),(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,⟨(R u103 Z2827 103),Z6528,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z441 65),Z4755,Z7757,(R u65 Z441 65)⟩,⟨(R (R Z1304 u81 81) u91 91),(R (R Z5247 u91 91) u96 96),(R (R Z1304 u81 81) u91 91),(R (R Z1304 u81 81) u91 91)⟩,⟨Z2244,(R Z5810 u102 102),Z2244,Z2244⟩,⟨(R Z3051 u91 91),(R Z6767 u88 88),(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨(R Z564 u91 91),(R (R Z4902 u60 60) u124 124),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1493 93),(R Z5386 u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2420 109),Z6062,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3413,Z6992,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R (R Z7417 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z959,Z5038,Z959,Z959⟩,⟨(R u40 Z1825 40),(R Z5552 u102 102),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2654 u60 60),(R (R Z6336 u16 16) u80 80),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4336 u102 102),Z7591,(R Z299 u102 102)⟩,⟨Z1151,(R (R Z5148 u100 100) u102 102),Z1151,Z1151⟩,⟨Z2156,(R (R (R Z5695 u60 60) u91 91) u124 124),Z2156,Z2156⟩,⟨(R u40 Z2854 40),Z6564,(R u40 Z2854 40),(R u40 Z2854 40)⟩⟩,⟨⟨Z480,(R Z4787 u91 91),Z480,Z480⟩,⟨Z1362,(R Z5278 u102 102),Z1362,Z1362⟩,⟨(R (R Z2292 u100 100) u124 124),Z5865,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3242,Z6817,Z3242,Z3242⟩⟩,⟨⟨Z593,(R Z4925 u91 91),Z593,Z593⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5434 u102 102),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2490 49),Z6108,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3462,(R (R Z7081 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z163,Z3793,(R (R Z7437 u16 16) u80 80),Z163⟩,⟨Z998,(R Z5063 u100 100),Z998,Z998⟩,⟨(R u109 Z1917 109),(R (R Z5587 u91 91) u96 96),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u62 Z2743 62),Z6434,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4568 u100 100),(R Z7654 u88 88),(R u103 Z336 103)⟩,⟨(R Z1196 u88 88),Z5182,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2183,(R (R (R (R Z5722 u60 60) u96 96) u102 102) u124 124),Z2183,Z2183⟩,⟨(R u49 Z2902 49),Z6640,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z502,(R Z4816 u100 100),Z502,Z502⟩,⟨Z1415,(R Z5316 u96 96),Z1415,Z1415⟩,⟨(R u109 Z2322 109),Z5988,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u62 Z3280 62),Z6845,(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4956 u100 100),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1569 29),(R Z5458 u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2518 113),Z6182,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3542,(R (R Z7191 u16 16) u80 80),Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3559,(R (R Z7197 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4962,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1624,(R Z5469 u100 100),Z1624,Z1624⟩,⟨(R u49 Z2527 49),Z6196,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z172,Z3810,(R (R Z7442 u16 16) u80 80),Z172⟩,⟨Z1009,Z5075,Z1009,Z1009⟩,⟨(R u40 Z1937 40),(R Z5597 u91 91),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u62 Z2754 62),(R Z6450 u88 88),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u103 Z344 103),(R (R (R Z4609 u60 60) u102 102) u124 124),(R Z7677 u88 88),(R u103 Z344 103)⟩,⟨Z1202,(R (R Z5191 u60 60) u124 124),Z1202,Z1202⟩,⟨Z2188,(R Z5737 u96 96),Z2188,Z2188⟩,⟨(R u113 Z2934 113),Z6658,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z507,(R Z4827 u96 96),Z507,Z507⟩,⟨Z1424,(R Z5329 u96 96),Z1424,Z1424⟩,⟨(R u109 Z2328 109),Z6002,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3314 u96 96) u126 126),Z6853,(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,(R (R Z7304 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z767,Z4990,Z767,Z767⟩,⟨Z1723,Z5502,Z1723,Z1723⟩,⟨(R u49 Z2578 49),Z6256,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R (R Z7460 u16 16) u80 80),(R u65 Z226 65)⟩,⟨(R u29 Z1050 29),(R (R Z5099 u60 60) u124 124),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u40 Z2042 40),Z5639,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R Z2811 u39 39),(R Z6488 u88 88),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4737,Z7716,(R (R Z400 u80 80) u88 88)⟩,⟨Z1219,(R Z5223 u91 91),Z1219,Z1219⟩,⟨Z2225,(R (R (R Z5776 u60 60) u100 100) u124 124),Z2225,Z2225⟩,⟨Z3016,(R (R Z6733 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨Z542,(R Z4864 u100 100),Z542,Z542⟩,⟨(R u29 Z1477 29),(R Z5368 u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2383 45),Z6036,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3355,(R (R Z6940 u16 16) u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3691,Z7359,(R u1 Z89 1)⟩,⟨(R u82 (R Z930 u81 81) 82),(R Z5011 u96 96),(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨Z1789,(R Z5535 u96 96),Z1789,Z1789⟩,⟨(R u113 Z2616 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z276,(R Z4077 u96 96),(R (R Z7486 u16 16) u80 80),Z276⟩,⟨Z1119,(R (R Z5128 u91 91) u100 100),Z1119,Z1119⟩,⟨(R u109 Z2115 109),(R (R Z5667 u91 91) u100 100),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2832 103),Z6546,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z459,Z4767,Z7782,Z459⟩,⟨(R Z1329 u18 18),(R Z5254 u91 91),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2253,(R (R Z5840 u60 60) u124 124),Z2253,Z2253⟩,⟨(R u62 Z3171 62),(R (R Z6782 u16 16) u80 80),(R u62 Z3171 62),(R u62 Z3171 62)⟩⟩,⟨⟨Z573,(R Z4910 u96 96),Z573,Z573⟩,⟨(R u93 Z1498 93),Z5407,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2435,Z6076,Z2435,Z2435⟩,⟨Z3430,Z7017,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u65 Z126 65)⟩,⟨Z981,(R (R Z5044 u60 60) u124 124),Z981,Z981⟩,⟨(R u40 Z1830 40),(R Z5558 u102 102),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R Z2677 u100 100),(R Z6404 u88 88),(R Z2677 u100 100),(R Z2677 u100 100)⟩⟩,⟨⟨Z321,(R Z4388 u102 102),Z7631,Z321⟩,⟨Z1167,(R Z5158 u102 102),Z1167,Z1167⟩,⟨Z2164,(R (R (R Z5702 u60 60) u91 91) u124 124),Z2164,Z2164⟩,⟨(R u40 Z2860 40),Z6580,(R u40 Z2860 40),(R u40 Z2860 40)⟩⟩,⟨⟨Z488,(R (R Z4796 u60 60) u124 124),Z488,Z488⟩,⟨Z1375,Z5293,Z1375,Z1375⟩,⟨(R u45 Z2306 45),Z5960,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3261,(R Z6823 u88 88),Z3261,Z3261⟩⟩,⟨⟨Z601,Z4933,Z601,Z601⟩,⟨(R (R Z1552 u96 96) u126 126),(R (R Z5443 u91 91) u96 96),(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,⟨(R u49 Z2499 49),Z6130,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3498,Z7106,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,Z7238,(R u1 Z18 1)⟩,⟨(R Z695 u16 16),(R Z4967 u91 91),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1630 u16 16),(R Z5476 u102 102),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2550 113),Z6210,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z179,Z3821,(R (R Z7447 u16 16) u80 80),Z179⟩,⟨(R u82 Z1018 82),Z5083,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u103 Z2015 103),(R (R (R Z5605 u60 60) u96 96) u124 124),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z6458 u88 88),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z353,(R (R Z4663 u60 60) u124 124),(R Z7687 u88 88),Z353⟩,⟨Z1206,(R Z5197 u96 96),Z1206,Z1206⟩,⟨Z2198,(R Z5742 u96 96),Z2198,Z2198⟩,⟨(R u62 Z2952 62),Z6672,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z511,(R (R Z4839 u91 91) u100 100),Z511,Z511⟩,⟨(R Z1437 u60 60),(R (R Z5337 u60 60) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6010,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3319,Z6864,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,Z7323,(R u1 Z44 1)⟩,⟨(R Z774 u80 80),(R Z4996 u91 91),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1736,Z5517,Z1736,Z1736⟩,⟨(R u49 Z2588 49),Z6272,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z244,Z3876,(R (R Z7471 u16 16) u80 80),Z244⟩,⟨(R u93 Z1077 93),Z5110,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 Z2046 40),Z5646,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2817,Z6500,Z2817,Z2817⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4741 u100 100),Z7736,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1255 29),Z5229,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2237,(R (R (R Z5799 u60 60) u102 102) u124 124),Z2237,Z2237⟩,⟨Z3037,(R (R Z6749 u16 16) u80 80),Z3037,Z3037⟩⟩,⟨⟨Z551,(R Z4872 u102 102),Z551,Z551⟩,⟨(R u93 Z1486 93),(R (R Z5373 u100 100) u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),(R (R Z6044 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3373,(R (R Z6944 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3715,Z7387,(R u1 Z99 1)⟩,⟨Z936,(R Z5022 u102 102),Z936,Z936⟩,⟨(R Z1815 u100 100),(R (R (R Z5539 u60 60) u96 96) u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2644,(R (R Z6316 u16 16) u80 80),Z2644,Z2644⟩⟩,⟨⟨Z287,Z4136,(R Z7576 u88 88),Z287⟩,⟨(R u82 Z1128 82),(R Z5137 u91 91),(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨(R u109 Z2128 109),(R (R (R (R Z5677 u60 60) u91 91) u102 102) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u40 Z2843 40),Z6554,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z470,(R Z4772 u91 91),Z7833,Z470⟩,⟨(R u82 Z1344 82),(R (R Z5259 u96 96) u102 102),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R Z2266 u60 60),(R (R Z5847 u60 60) u124 124),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u62 (R Z3182 u61 61) 62),(R (R Z6787 u16 16) u80 80),(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨Z580,Z4917,Z580,Z580⟩,⟨(R u29 Z1502 29),(R (R Z5412 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2473,Z6086,Z2473,Z2473⟩,⟨Z3451,(R (R Z7069 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u65 Z130 65)⟩,⟨(R (R Z986 u81 81) u91 91),Z5050,(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,⟨Z1834,(R (R Z5574 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u49 Z2682 49),Z6414,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z329,(R (R Z4476 u91 91) u100 100),(R Z7640 u88 88),Z329⟩,⟨Z1186,(R Z5164 u102 102),Z1186,Z1186⟩,⟨Z2174,(R (R Z5711 u96 96) u100 100),Z2174,Z2174⟩,⟨Z2877,Z6588,Z2877,Z2877⟩⟩,⟨⟨Z495,(R Z4804 u102 102),Z495,Z495⟩,⟨Z1382,Z5302,Z1382,Z1382⟩,⟨(R u109 Z2315 109),(R (R Z5970 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u62 Z3267 62),Z6830,(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨Z611,(R Z4940 u91 91),Z611,Z611⟩,⟨(R u29 Z1556 29),(R Z5448 u91 91),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),Z6148,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3506,Z7126,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,Z7251,(R u65 Z23 65)⟩,⟨(R Z720 u80 80),(R (R Z4976 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5488,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2554 113),Z6228,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3842,(R (R Z7451 u16 16) u80 80),(R Z189 u100 100)⟩,⟨Z1025,Z5089,Z1025,Z1025⟩,⟨(R u103 Z2022 103),(R (R (R Z5614 u60 60) u100 100) u124 124),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z6472 u88 88),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z359,(R (R Z4700 u60 60) u124 124),Z7692,Z359⟩,⟨Z1210,(R Z5210 u91 91),Z1210,Z1210⟩,⟨Z2211,(R (R (R Z5747 u60 60) u96 96) u124 124),Z2211,Z2211⟩,⟨Z2982,Z6692,Z2982,Z2982⟩⟩,⟨⟨Z522,(R Z4848 u91 91),Z522,Z522⟩,⟨(R (R (R Z1462 u91 91) u96 96) u124 124),Z5347,(R (R (R Z1462 u91 91) u96 96) u124 124),(R (R (R Z1462 u91 91) u96 96) u124 124)⟩,⟨(R u45 Z2336 45),Z6018,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3325,Z6883,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,Z7343,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5001 u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5523 u91 91) u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2602 113),Z6284,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z261,Z3880,(R (R Z7476 u16 16) u80 80),Z261⟩,⟨(R Z1091 u81 81),(R Z5115 u91 91),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u40 Z2050 40),(R (R (R Z5654 u91 91) u96 96) u102 102),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u103 Z2821 103),Z6516,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4748 u60 60) u124 124),Z7749,(R u1 Z420 1)⟩,⟨(R u93 Z1286 93),(R Z5238 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2241,(R Z5806 u102 102),Z2241,Z2241⟩,⟨(R (R Z3048 u91 91) u124 124),Z6758,(R (R Z3048 u91 91) u124 124),(R (R Z3048 u91 91) u124 124)⟩⟩,⟨⟨(R Z561 u91 91),(R (R Z4891 u60 60) u124 124),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u93 Z1490 93),(R (R (R Z5379 u60 60) u100 100) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2411 109),(R Z6056 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3385,(R Z6981 u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3722,(R (R Z7413 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z955,(R (R (R Z5026 u60 60) u102 102) u124 124),Z955,Z955⟩,⟨Z1822,(R Z5546 u100 100),Z1822,Z1822⟩,⟨Z2651,(R (R Z6328 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R Z296 u102 102),(R Z4276 u100 100),Z7581,(R Z296 u102 102)⟩,⟨(R Z1145 u88 88),(R Z5143 u96 96),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2150,(R Z5692 u91 91),Z2150,Z2150⟩,⟨(R u40 Z2850 40),Z6560,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨Z476,(R (R Z4781 u60 60) u124 124),Z7852,Z476⟩,⟨Z1352,(R (R (R Z5265 u60 60) u96 96) u124 124),Z1352,Z1352⟩,⟨Z2281,Z5859,Z2281,Z2281⟩,⟨(R Z3233 u61 61),(R (R Z6792 u16 16) u80 80),(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩,⟨⟨(R Z588 u16 16),Z4922,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1506 29),Z5427,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6094,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3456,(R (R Z7077 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z160,Z3771,(R (R (R Z7433 u16 16) u80 80) u88 88),Z160⟩,⟨Z995,Z5058,Z995,Z995⟩,⟨Z1871,Z5580,Z1871,Z1871⟩,⟨Z2731,Z6428,Z2731,Z2731⟩⟩,⟨⟨(R u103 Z333 103),(R (R (R Z4544 u60 60) u96 96) u124 124),(R Z7645 u88 88),(R u103 Z333 103)⟩,⟨Z1193,Z5177,Z1193,Z1193⟩,⟨Z2178,(R (R Z5719 u96 96) u102 102),Z2178,Z2178⟩,⟨(R (R Z2891 u88 88) u104 104),Z6630,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z499,Z4812,Z499,Z499⟩,⟨Z1386,(R (R Z5311 u60 60) u124 124),Z1386,Z1386⟩,⟨(R u109 Z2319 109),(R Z5982 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3274,Z6838,Z3274,Z3274⟩⟩,⟨⟨Z615,Z4952,Z615,Z615⟩,⟨(R u29 Z1566 29),(R Z5453 u91 91),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2513 113),Z6162,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3531,Z7169,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R (R Z7297 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z745 u16 16),(R Z4981 u100 100),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5496 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 (R u82 Z2558 82) 113),(R Z6246 u88 88),(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩⟩,⟨⟨(R Z193 u100 100),Z3854,(R (R Z7456 u16 16) u80 80),(R Z193 u100 100)⟩,⟨Z1035,(R Z5093 u102 102),Z1035,Z1035⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R (R Z5622 u60 60) u102 102) u124 124),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2802,(R Z6480 u88 88),Z2802,Z2802⟩⟩,⟨⟨(R u40 Z366 40),Z4733,Z7703,(R u40 Z366 40)⟩,⟨Z1215,Z5216,Z1215,Z1215⟩,⟨Z2220,(R (R (R (R Z5758 u60 60) u100 100) u102 102) u124 124),Z2220,Z2220⟩,⟨(R (R Z2995 u124 124) u126 126),Z6721,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z535,(R Z4855 u96 96),Z535,Z535⟩,⟨(R u29 Z1469 29),(R Z5358 u91 91),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2356 109),Z6026,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3339,(R (R Z6935 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3651,Z7351,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z923 82),(R Z5006 u96 96),(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1785,(R Z5528 u91 91),Z1785,Z1785⟩,⟨(R u113 Z2612 113),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z265,Z3885,(R (R Z7481 u16 16) u80 80),Z265⟩,⟨Z1111,Z5122,Z1111,Z1111⟩,⟨(R u40 Z2056 40),(R (R Z5659 u91 91) u96 96),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z2828,Z6534,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z446 65),(R Z4757 u96 96),Z7758,(R u65 Z446 65)⟩,⟨Z1307,(R (R Z5248 u91 91) u100 100),Z1307,Z1307⟩,⟨Z2246,(R (R (R Z5811 u60 60) u102 102) u124 124),Z2246,Z2246⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6769,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z565,Z4904,Z565,Z565⟩,⟨(R u93 Z1494 93),(R (R (R Z5387 u60 60) u102 102) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2421 109),Z6064,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3415,Z6994,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3739,(R (R Z7419 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z960,(R (R Z5039 u60 60) u124 124),Z960,Z960⟩,⟨Z1826,(R Z5553 u102 102),Z1826,Z1826⟩,⟨Z2661,(R (R Z6340 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨Z300,Z4353,Z7603,Z300⟩,⟨Z1154,(R Z5150 u100 100),Z1154,Z1154⟩,⟨Z2157,(R Z5697 u91 91),Z2157,Z2157⟩,⟨(R u40 Z2856 40),Z6566,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z482,(R Z4788 u96 96),Z482,Z482⟩,⟨Z1363,(R Z5279 u102 102),Z1363,Z1363⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R Z5867 u60 60) u124 124),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3244,(R Z6818 u88 88),Z3244,Z3244⟩⟩,⟨⟨Z594,(R Z4926 u96 96),Z594,Z594⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5438,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2491 49),(R (R Z6110 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3463,(R Z7095 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z164,Z3794,(R (R Z7438 u16 16) u80 80),Z164⟩,⟨Z999,Z5069,Z999,Z999⟩,⟨(R u40 Z1925 40),(R Z5591 u91 91),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u62 Z2748 62),Z6436,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z340,(R Z4576 u100 100),(R Z7656 u88 88),Z340⟩,⟨(R Z1197 u88 88),Z5183,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2184,(R (R Z5724 u96 96) u102 102),Z2184,Z2184⟩,⟨(R u49 Z2908 49),Z6644,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z503,(R Z4817 u102 102),Z503,Z503⟩,⟨Z1416,(R Z5317 u100 100),Z1416,Z1416⟩,⟨(R u109 Z2323 109),Z5990,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3284,Z6846,Z3284,Z3284⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4957 u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1593 93),(R Z5459 u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6184,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3545,(R (R Z7192 u16 16) u80 80),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3561,(R (R Z7199 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z671,(R (R Z4963 u60 60) u124 124),Z671,Z671⟩,⟨(R Z1627 u16 16),(R (R (R Z5470 u60 60) u100 100) u124 124),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2528 49),Z6198,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z173,Z3811,(R (R Z7443 u16 16) u80 80),Z173⟩,⟨(R Z1010 u18 18),(R Z5076 u91 91),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u40 Z1940 40),(R (R Z5599 u96 96) u102 102),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2757,(R Z6452 u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u103 Z345 103),(R (R (R Z4611 u60 60) u102 102) u124 124),(R Z7681 u88 88),(R u103 Z345 103)⟩,⟨Z1203,Z5193,Z1203,Z1203⟩,⟨Z2189,(R Z5738 u96 96),Z2189,Z2189⟩,⟨(R u113 Z2939 113),Z6660,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z508,Z4831,Z508,Z508⟩,⟨Z1425,(R Z5330 u100 100),Z1425,Z1425⟩,⟨Z2329,Z6004,Z2329,Z2329⟩,⟨(R (R (R Z3316 u96 96) u124 124) u126 126),Z6854,(R (R (R Z3316 u96 96) u124 124) u126 126),(R (R (R Z3316 u96 96) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,(R (R Z7305 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z771 u80 80),(R (R Z4991 u91 91) u96 96),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1733,(R (R Z5503 u60 60) u124 124),Z1733,Z1733⟩,⟨(R u49 Z2579 49),Z6260,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3873,(R (R Z7468 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R u29 Z1051 29),(R Z5103 u91 91),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u40 Z2043 40),(R (R Z5640 u60 60) u124 124),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R Z2812 u39 39),(R Z6490 u88 88),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4738,Z7720,(R (R Z401 u80 80) u104 104)⟩,⟨Z1220,(R Z5224 u96 96),Z1220,Z1220⟩,⟨Z2229,(R (R (R Z5780 u60 60) u100 100) u124 124),Z2229,Z2229⟩,⟨Z3018,Z6735,Z3018,Z3018⟩⟩,⟨⟨Z543,(R (R (R Z4865 u60 60) u100 100) u124 124),Z543,Z543⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5369 u96 96),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2385 45),Z6038,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3357,(R (R Z6941 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3708,Z7364,(R u1 Z90 1)⟩,⟨(R u82 (R Z932 u81 81) 82),(R Z5014 u100 100),(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨(R Z1791 u39 39),(R Z5536 u96 96),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2617 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z281,Z4105,(R (R Z7487 u16 16) u80 80),Z281⟩,⟨(R Z1120 u18 18),(R (R Z5129 u91 91) u102 102),(R Z1120 u18 18),(R Z1120 u18 18)⟩,⟨(R u109 Z2116 109),(R (R (R (R Z5669 u60 60) u91 91) u100 100) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2833 103),Z6548,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z460,Z4768,Z7796,Z460⟩,⟨Z1330,(R (R (R Z5255 u60 60) u91 91) u124 124),Z1330,Z1330⟩,⟨Z2255,Z5842,Z2255,Z2255⟩,⟨(R u62 (R Z3179 u61 61) 62),(R (R Z6783 u16 16) u80 80),(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩,⟨⟨Z574,(R Z4911 u100 100),Z574,Z574⟩,⟨(R u93 Z1499 93),Z5408,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u40 Z2440 40),Z6078,(R u40 Z2440 40),(R u40 Z2440 40)⟩,⟨Z3433,Z7055,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u65 Z127 65)⟩,⟨(R (R Z983 u81 81) u91 91),Z5046,(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,⟨(R u40 Z1831 40),Z5566,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R Z2678 u100 100) u124 124),Z6408,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z4457 u60 60) u124 124),(R Z7633 u88 88),(R Z322 u39 39)⟩,⟨Z1169,(R Z5159 u102 102),Z1169,Z1169⟩,⟨Z2165,(R Z5704 u91 91),Z2165,Z2165⟩,⟨Z2867,Z6582,Z2867,Z2867⟩⟩,⟨⟨Z489,Z4799,Z489,Z489⟩,⟨Z1376,(R (R Z5295 u60 60) u124 124),Z1376,Z1376⟩,⟨(R (R u45 Z2312 45) u61 61),Z5962,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3263,(R Z6825 u88 88),Z3263,Z3263⟩⟩,⟨⟨Z605,(R (R Z4934 u60 60) u124 124),Z605,Z605⟩,⟨Z1553,(R (R Z5444 u91 91) u100 100),Z1553,Z1553⟩,⟨(R u49 Z2505 49),Z6132,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3500,(R Z7112 u88 88),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,Z7239,(R u65 Z19 65)⟩,⟨Z696,Z4973,Z696,Z696⟩,⟨(R Z1631 u16 16),(R Z5477 u102 102),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2551 113),Z6212,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z181,Z3823,(R (R Z7448 u16 16) u80 80),Z181⟩,⟨(R u82 Z1019 82),(R (R Z5085 u60 60) u124 124),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u103 Z2016 103),(R (R Z5608 u100 100) u102 102),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2782 u126 126),(R Z6460 u88 88),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z354,(R (R Z4683 u60 60) u124 124),Z7688,Z354⟩,⟨Z1207,(R (R Z5205 u60 60) u124 124),Z1207,Z1207⟩,⟨Z2199,(R Z5743 u96 96),Z2199,Z2199⟩,⟨(R u62 Z2963 62),Z6674,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z512,(R (R Z4840 u91 91) u102 102),Z512,Z512⟩,⟨Z1453,(R Z5341 u96 96),Z1453,Z1453⟩,⟨(R u45 Z2333 45),Z6012,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3320,Z6868,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,(R Z7332 u88 88),(R u65 Z62 65)⟩,⟨Z776,(R Z4997 u91 91),Z776,Z776⟩,⟨Z1737,(R (R Z5518 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u49 Z2589 49),Z6276,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z247,Z3877,(R (R Z7472 u16 16) u80 80),Z247⟩,⟨(R u93 Z1082 93),Z5111,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 Z2047 40),(R (R Z5647 u60 60) u124 124),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2818,Z6508,Z2818,Z2818⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4744,Z7738,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1260 29),Z5230,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2238,(R Z5801 u102 102),Z2238,Z2238⟩,⟨Z3042,Z6753,Z3042,Z3042⟩⟩,⟨⟨Z556,(R (R (R Z4873 u60 60) u102 102) u124 124),Z556,Z556⟩,⟨(R u93 Z1487 93),(R Z5375 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2398 45),Z6050,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3375,(R (R Z6945 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,Z7396,(R u1 Z100 1)⟩,⟨Z941,(R Z5023 u102 102),Z941,Z941⟩,⟨(R u40 Z1819 40),(R Z5541 u96 96),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2647,(R (R Z6322 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z290,Z4137,(R Z7577 u88 88),Z290⟩,⟨Z1131,(R (R Z5139 u96 96) u102 102),Z1131,Z1131⟩,⟨Z2133,(R (R Z5679 u91 91) u102 102),Z2133,Z2133⟩,⟨Z2844,Z6556,Z2844,Z2844⟩⟩,⟨⟨Z471,(R Z4773 u96 96),Z7836,Z471⟩,⟨(R u82 Z1347 82),(R Z5262 u96 96),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2269,(R (R Z5851 u60 60) u124 124),Z2269,Z2269⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z6788 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z581,(R (R Z4918 u60 60) u124 124),Z581,Z581⟩,⟨(R u29 Z1503 29),(R (R Z5416 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2482 u104 104),Z6088,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3452,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3765,(R (R (R Z7430 u16 16) u80 80) u88 88),Z141⟩,⟨(R (R Z988 u81 81) u91 91),(R (R Z5051 u60 60) u124 124),(R (R Z988 u81 81) u91 91),(R (R Z988 u81 81) u91 91)⟩,⟨(R u40 Z1835 40),Z5576,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2708 113),Z6416,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z330 103),(R (R (R Z4503 u60 60) u91 91) u124 124),(R Z7641 u88 88),(R u103 Z330 103)⟩,⟨Z1190,Z5172,Z1190,Z1190⟩,⟨Z2175,(R (R Z5712 u96 96) u100 100),Z2175,Z2175⟩,⟨(R Z2888 u88 88),Z6592,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z496,Z4806,Z496,Z496⟩,⟨Z1383,(R (R Z5304 u60 60) u124 124),Z1383,Z1383⟩,⟨(R u109 Z2316 109),(R (R Z5972 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u62 Z3268 62),Z6832,(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨(R Z612 u80 80),Z4948,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1557 29),(R Z5449 u91 91),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2509 113),Z6152,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3512,Z7138,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,Z7264,(R u65 Z24 65)⟩,⟨(R Z721 u80 80),Z4978,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5491 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 (R u82 Z2555 82) 113),(R (R Z6234 u16 16) u80 80),(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3843,(R (R Z7452 u16 16) u80 80),(R Z190 u100 100)⟩,⟨(R u82 Z1029 82),(R Z5090 u91 91),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5618 u102 102),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R (R Z2786 u102 102) u126 126),(R Z6474 u88 88),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R u40 Z360 40),(R (R Z4711 u60 60) u124 124),Z7694,(R u40 Z360 40)⟩,⟨Z1211,(R Z5211 u96 96),Z1211,Z1211⟩,⟨Z2212,(R (R (R Z5751 u60 60) u96 96) u124 124),Z2212,Z2212⟩,⟨Z2992,Z6696,Z2992,Z2992⟩⟩,⟨⟨Z524,(R (R Z4849 u96 96) u100 100),Z524,Z524⟩,⟨(R (R (R Z1464 u91 91) u96 96) u124 124),(R (R Z5349 u60 60) u124 124),(R (R (R Z1464 u91 91) u96 96) u124 124),(R (R (R Z1464 u91 91) u96 96) u124 124)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6020,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3331,(R (R Z6886 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,Z7344,(R u65 Z66 65)⟩,⟨(R u82 Z920 82),(R (R Z5002 u96 96) u100 100),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5525 u91 91),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2603 113),Z6288,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z262,Z3881,(R (R Z7477 u16 16) u80 80),Z262⟩,⟨Z1095,(R Z5117 u100 100),Z1095,Z1095⟩,⟨(R u40 (R Z2051 u39 39) 40),(R (R Z5656 u91 91) u96 96),(R u40 (R Z2051 u39 39) 40),(R u40 (R Z2051 u39 39) 40)⟩,⟨Z2822,Z6520,Z2822,Z2822⟩⟩,⟨⟨(R u65 Z434 65),Z4750,Z7754,(R u65 Z434 65)⟩,⟨(R u93 Z1287 93),Z5243,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2242,(R Z5807 u102 102),Z2242,Z2242⟩,⟨(R (R Z3049 u91 91) u124 124),(R (R Z6764 u16 16) u80 80),(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨(R Z562 u91 91),(R (R Z4895 u60 60) u124 124),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u93 Z1491 93),(R Z5383 u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2412 109),Z6058,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3390,Z6982,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3725,(R (R Z7414 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z957,(R Z5028 u102 102),Z957,Z957⟩,⟨(R u40 Z1823 40),(R Z5547 u100 100),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2652 u60 60),(R (R Z6330 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z297 u102 102),Z4316,Z7585,(R Z297 u102 102)⟩,⟨Z1148,(R Z5144 u96 96),Z1148,Z1148⟩,⟨Z2151,(R Z5693 u91 91),Z2151,Z2151⟩,⟨(R u40 Z2852 40),Z6561,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z477,Z4784,Z477,Z477⟩,⟨(R u82 Z1353 82),(R (R Z5268 u100 100) u102 102),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z5861 u60 60) u124 124),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R Z3234 u61 61),Z6808,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R Z590 u16 16),Z4923,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5428 u60 60) u124 124),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6096,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3458,(R (R Z7078 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z161,Z3773,(R (R Z7434 u16 16) u80 80),Z161⟩,⟨Z996,Z5060,Z996,Z996⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5581 u60 60) u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2734,Z6430,Z2734,Z2734⟩⟩,⟨⟨Z334,(R (R Z4553 u100 100) u102 102),(R Z7646 u88 88),Z334⟩,⟨Z1194,Z5179,Z1194,Z1194⟩,⟨Z2180,(R (R Z5720 u96 96) u102 102),Z2180,Z2180⟩,⟨(R (R Z2892 u88 88) u104 104),Z6632,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z500,(R Z4814 u91 91),Z500,Z500⟩,⟨Z1413,Z5313,Z1413,Z1413⟩,⟨(R u109 Z2320 109),(R Z5984 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u62 Z3278 62),Z6841,(R u62 Z3278 62),(R u62 Z3278 62)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4954 u91 91),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5455 u96 96) u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),Z6164,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3536,(R (R Z7173 u16 16) u80 80),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3615,(R (R Z7298 u16 16) u80 80),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z746 u16 16),Z4986,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5498,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2575,(R Z6248 u88 88),Z2575,Z2575⟩⟩,⟨⟨Z194,Z3857,(R (R Z7457 u16 16) u80 80),Z194⟩,⟨(R Z1040 u88 88),Z5096,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5624 u102 102),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2805,(R Z6482 u88 88),Z2805,Z2805⟩⟩,⟨⟨(R u40 Z369 40),Z4734,Z7704,(R u40 Z369 40)⟩,⟨Z1216,Z5218,Z1216,Z1216⟩,⟨Z2222,(R (R Z5760 u100 100) u102 102),Z2222,Z2222⟩,⟨(R Z2996 u124 124),Z6724,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z536,(R (R (R Z4856 u60 60) u96 96) u124 124),Z536,Z536⟩,⟨(R u29 Z1470 29),(R (R (R Z5360 u60 60) u91 91) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2359 109),Z6030,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3340,(R (R Z6936 u16 16) u80 80),Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,Z7353,(R u65 Z70 65)⟩,⟨(R u82 Z924 82),(R Z5007 u96 96),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R Z1786 u39 39),(R (R (R Z5529 u60 60) u91 91) u124 124),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2613 113),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z267,Z3886,(R (R Z7482 u16 16) u80 80),Z267⟩,⟨(R Z1116 u18 18),(R (R Z5124 u60 60) u124 124),(R Z1116 u18 18),(R Z1116 u18 18)⟩,⟨(R u45 Z2084 45),(R (R (R (R Z5660 u60 60) u91 91) u96 96) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2829 103),Z6536,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4758 u100 100),Z7768,(R u65 Z447 65)⟩,⟨Z1311,(R (R Z5249 u91 91) u102 102),Z1311,Z1311⟩,⟨Z2247,(R (R (R Z5815 u60 60) u102 102) u124 124),Z2247,Z2247⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6770,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z567,Z4906,Z567,Z567⟩,⟨(R u93 Z1495 93),(R Z5389 u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6066,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3417,Z6995,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3741,(R (R Z7421 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z962,Z5041,Z962,Z962⟩,⟨Z1827,(R Z5554 u102 102),Z1827,Z1827⟩,⟨Z2667,(R (R Z6342 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨Z308,(R (R Z4357 u60 60) u124 124),Z7618,Z308⟩,⟨Z1155,(R Z5151 u100 100),Z1155,Z1155⟩,⟨Z2158,(R Z5698 u91 91),Z2158,Z2158⟩,⟨(R u40 Z2857 40),Z6574,(R u40 Z2857 40),(R u40 Z2857 40)⟩⟩,⟨⟨Z483,(R Z4789 u100 100),Z483,Z483⟩,⟨Z1368,(R Z5281 u102 102),Z1368,Z1368⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R Z5870 u60 60) u124 124),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3258,(R Z6819 u88 88),Z3258,Z3258⟩⟩,⟨⟨Z595,(R Z4928 u102 102),Z595,Z595⟩,⟨(R u93 Z1531 93),Z5439,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2495 49),Z6118,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3464,Z7096,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z165,Z3795,(R (R Z7439 u16 16) u80 80),Z165⟩,⟨Z1006,(R (R Z5070 u60 60) u124 124),Z1006,Z1006⟩,⟨Z1931,(R Z5592 u91 91),Z1931,Z1931⟩,⟨(R u62 Z2749 62),Z6438,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u103 Z341 103),(R (R (R Z4579 u60 60) u100 100) u124 124),(R Z7673 u88 88),(R u103 Z341 103)⟩,⟨(R Z1198 u88 88),(R (R Z5184 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2185,(R Z5732 u96 96),Z2185,Z2185⟩,⟨(R u113 Z2921 113),Z6648,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z504,Z4819,Z504,Z504⟩,⟨Z1418,Z5322,Z1418,Z1418⟩,⟨(R u109 Z2324 109),Z5992,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3298,Z6847,Z3298,Z3298⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4959,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1594 93),(R Z5460 u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),(R Z6186 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3547,(R (R Z7193 u16 16) u80 80),Z3547,Z3547⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33819 ok33819)
