import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s41630 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 66528440148023) (lf 8781388846397831544844) (lf 155653)) (node (lf 3154468875) (lf 3342709) (lf 8781713156148537688168) (lf 3154468875)) (node (lf 48933166964805) (lf 1080956277062172688) (lf 48933166964805) (lf 48933166964805)) (node (lf 778327) (lf 7896125303430559924288) (lf 778327) (lf 778327))) (node (node (lf 1140924421) (lf 14020088513050138345532) (lf 11812372500) (lf 1140924421)) (node (lf 8781505959783715651726) (lf 138551552344080) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928820162573) (lf 1135039055815114768) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449944167) (lf 9372081032898448162936) (lf 7449944167) (lf 7449944167))) (node (node (lf 1225023080250834952) (lf 3195173) (lf 9076689887159191650340) (lf 1225023080250834952)) (node (lf 135802102669463) (lf 1080959579020197934) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709085556937) (lf 8264925065921484406828) (lf 123709085556937) (lf 123709085556937)) (node (lf 15906726059) (lf 1507451) (lf 15906726059) (lf 15906726059))) (node (node (lf 11611218085) (lf 3375437) (lf 16376004724) (lf 11611218085)) (node (lf 12953575607) (lf 963882476215304227) (lf 12953575607) (lf 12953575607)) (node (lf 9076798002144061571222) (lf 9150485876150976970798) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144046262788374702) (lf 8707601867903835865096) (lf 1144046262788374702) (lf 1144046262788374702)))) (node (node (node (lf 1335443) (lf 136905775440055) (lf 108861046964236) (lf 1335443)) (node (lf 11068532865973856059428) (lf 3506557) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 48933703852041) (lf 900815587817930768) (lf 48933703852041) (lf 48933703852041)) (node (lf 15101321433) (lf 9372062987713613070400) (lf 15101321433) (lf 15101321433))) (node (node (lf 2885787659) (lf 1148555360443547838) (lf 90170020102166) (lf 2885787659)) (node (lf 1080969475564880040) (lf 1008898681950502947) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 130306155323589) (lf 9150368779262130241576) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911015) (lf 1130484879725854732) (lf 16040911015) (lf 16040911015))) (node (node (lf 3691175955) (lf 3309867) (lf 882806693175001126) (lf 3691175955)) (node (lf 136902151184567) (lf 963870381587324982) (lf 136902151184567) (lf 136902151184567)) (node (lf 1728659) (lf 9150449846254446313516) (lf 1728659) (lf 1728659)) (node (lf 68726792429613) (lf 1130522267685158992) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 88859811120682653817520134) (lf 3359063) (lf 15839199340) (lf 88859811120682653817520134)) (node (lf 21475369020) (lf 1144026463994478659) (lf 21475369020) (lf 21475369020)) (node (lf 15101272279) (lf 9371954891426951331886) (lf 15101272279) (lf 15101272279)) (node (lf 132507192074417) (lf 11812274184) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 11074084997) (lf 66528440393833) (lf 7305649321597894688782) (lf 11074084997)) (node (lf 8707709976289488486564) (lf 95662008287248) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595147913) (lf 1144014369366392848) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990887) (lf 9298276015816687157320) (lf 1990887) (lf 1990887))) (node (node (lf 5167521805) (lf 3514795) (lf 7969930271034297679894) (lf 5167521805)) (node (lf 16443138197) (lf 864785690951942188) (lf 16443138197) (lf 16443138197)) (node (lf 6376005647) (lf 9371810772940340330536) (lf 6376005647) (lf 6376005647)) (node (lf 62129453998121) (lf 1130534358420930582) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1261056275651919880) (lf 3506487) (lf 108864000622662) (lf 1261056275651919880)) (node (lf 11585104751533025017898) (lf 918839888039215168) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 16443285653) (lf 8265105209906579554348) (lf 16443285653) (lf 16443285653)) (node (lf 139104127590605) (lf 16846258284) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 57727112224777) (lf 3440993) (lf 118760409858116) (lf 57727112224777)) (node (lf 1613893) (lf 1080987068958376032) (lf 1613893) (lf 1613893)) (node (lf 778315) (lf 8855337975369133785142) (lf 778315) (lf 778315)) (node (lf 7986896979) (lf 7969885227341442498568) (lf 7986896979) (lf 7986896979)))) (node (node (node (lf 2617434119) (lf 1121531563521933528) (lf 7969930266636251168782) (lf 2617434119)) (node (lf 91277957943849737030778894) (lf 112163272884240) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8560262142083443753096) (lf 963882476215304208) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315693605) (lf 9298167937122211463254) (lf 7315693605) (lf 7315693605))) (node (node (lf 1140973575) (lf 3457297) (lf 101166882258980) (lf 1140973575)) (node (lf 1499191) (lf 1116987276527599660) (lf 1499191) (lf 1499191)) (node (lf 7583965257) (lf 9150548923247225389096) (lf 7583965257) (lf 7583965257)) (node (lf 136904835899561) (lf 16845832368) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1835200) (lf 3227973) (lf 972891880533196880) (lf 1835200)) (node (lf 499757) (lf 918844280247222339) (lf 499757) (lf 499757)) (node (lf 103366625961301253300994070) (lf 7527091332868290822190) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7584210991) (lf 8559928836122088685576) (lf 7584210991) (lf 7584210991))) (node (node (lf 128104984289445) (lf 3178861) (lf 8707836094666878156880) (lf 128104984289445)) (node (lf 5839069255) (lf 1135043456478969976) (lf 5839069255) (lf 5839069255)) (node (lf 6510321741) (lf 9150593966940080570422) (lf 6510321741) (lf 6510321741)) (node (lf 2007283) (lf 129751499767816) (lf 2007283) (lf 2007283))))) (node (node (node (node (lf 1106053) (lf 69826975162455) (lf 891809492638416908) (lf 1106053)) (node (lf 11611234443) (lf 3408249) (lf 130857722298476) (lf 11611234443)) (node (lf 57729796874311) (lf 783720896249823248) (lf 57729796874311) (lf 57729796874311)) (node (lf 17114603743) (lf 9371864829330008408128) (lf 17114603743) (lf 17114603743))) (node (node (lf 4899086345) (lf 1139548161054572732) (lf 12349243412) (lf 4899086345)) (node (lf 106114751783085) (lf 774711505823563816) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344237589254090412032012) (lf 1144052852273938448) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7986864231) (lf 138000521560072) (lf 7986864231) (lf 7986864231))) (node (node (lf 5570207763) (lf 3326245) (lf 8707836070477622345764) (lf 5570207763)) (node (lf 135802505322647) (lf 1135014320159031342) (lf 135802505322647) (lf 135802505322647)) (node (lf 1080987069898653896) (lf 9371729710346070769708) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9224444023324234301610) (lf 1130531062973005892) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11611185285) (lf 3539277) (lf 13154844740) (lf 11611185285)) (node (lf 12819292335) (lf 1008918479804039244) (lf 12819292335) (lf 12819292335)) (node (lf 1777753) (lf 8265060175009817395246) (lf 1777753) (lf 1777753)) (node (lf 62129856946281) (lf 7674593206973476683784) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 872488965) (lf 135805995245751) (lf 8707836057283482812428) (lf 872488965)) (node (lf 97318390292645) (lf 3408255) (lf 97318390292645) (lf 97318390292645)) (node (lf 99135754491495030974873608) (lf 1080959575597105168) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15101272273) (lf 9150503904843137646664) (lf 15101272273) (lf 15101272273))) (node (node (lf 11476770955) (lf 3187075) (lf 882802294054748182) (lf 11476770955)) (node (lf 7717969971) (lf 1080956280485314600) (lf 7717969971) (lf 7717969971)) (node (lf 121509793800333) (lf 7527091329569755938856) (lf 121509793800333) (lf 121509793800333)) (node (lf 9076870068535266164902) (lf 1130517865075179532) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5838921751) (lf 3359023) (lf 1062950678270148646) (lf 5838921751)) (node (lf 16711622825) (lf 1080963973643788342) (lf 16711622825) (lf 16711622825)) (node (lf 16443449555) (lf 7896107278036934131756) (lf 16443449555) (lf 16443449555)) (node (lf 139104396091627) (lf 1130537660848177232) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 127005875314855) (lf 3490135) (lf 16510287990) (lf 127005875314855)) (node (lf 12953559217) (lf 1080981565829988419) (lf 12953559217) (lf 12953559217)) (node (lf 136904298930391) (lf 9298276001523035996206) (lf 136904298930391) (lf 136904298930391)) (node (lf 132507057660081) (lf 972878683709308936) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 13221601413) (lf 1693419988264583272) (lf 9002749776382260445198) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 100060054863888) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107668906181) (lf 1008911876090232848) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925315) (lf 9150548943038434689100) (lf 1925315) (lf 1925315))) (node (node (lf 5167751181) (lf 3293449) (lf 8707908120375079010326) (lf 5167751181)) (node (lf 12416491669) (lf 918828887084204067) (lf 12416491669) (lf 12416491669)) (node (lf 12322920488879407054918) (lf 8855337967672552390696) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 108807456308923179341512744) (lf 1130512369127571492) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 4093812749) (lf 3506491) (lf 129754721550444) (lf 4093812749)) (node (lf 2056381) (lf 963875879145463872) (lf 2056381) (lf 2056381)) (node (lf 1098997070428668052) (lf 9371909854331165917228) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 9298240007368016167116) (lf 16846323828) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1333122667058069512) (lf 3539297) (lf 7969930297422576746566) (lf 1333122667058069512)) (node (lf 11953940559313576148996) (lf 1144037463741677664) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1827037) (lf 7896125297933001785398) (lf 1827037) (lf 1827037)) (node (lf 16577880243) (lf 8560226073697495678984) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 10134560903) (lf 1121531562716496056) (lf 118756785979406) (lf 10134560903)) (node (lf 105015240155303) (lf 123156241842192) (lf 105015240155303) (lf 105015240155303)) (node (lf 876619) (lf 1135019264605519888) (lf 876619) (lf 876619)) (node (lf 15906709733) (lf 9372026971011221946454) (lf 15906709733) (lf 15906709733))) (node (node (lf 9961448974183116652550) (lf 3408153) (lf 11812503588) (lf 9961448974183116652550)) (node (lf 11437260579116744491030) (lf 1144008871808172067) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 7583965201) (lf 9150593959243499175976) (lf 7583965201) (lf 7583965201)) (node (lf 132506789159081) (lf 138004279984232) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 352291) (lf 3162439) (lf 1098992670099800144) (lf 352291)) (node (lf 12953559213) (lf 963880284506996808) (lf 12953559213) (lf 12953559213)) (node (lf 103367511432038389123694614) (lf 9150404811357684154414) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7449927727) (lf 7674512142180183867400) (lf 7449927727) (lf 7449927727))) (node (node (lf 101716705222793) (lf 3342701) (lf 129756331606096) (lf 101716705222793)) (node (lf 98531217821732469624815622) (lf 1144050653250650179) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 761933) (lf 9298239977124063477814) (lf 761933) (lf 761933)) (node (lf 16712114405) (lf 6051171644292049518604) (lf 16712114405) (lf 16712114405))))) (node (node (node (node (lf 1597573) (lf 113038991888536552793096246) (lf 1062946278478807052) (lf 1597573)) (node (lf 15771984011) (lf 3539321) (lf 15771984011) (lf 15771984011)) (node (lf 57729259986953) (lf 918828887084204048) (lf 57729259986953) (lf 57729259986953)) (node (lf 2089183) (lf 9371909865326282195008) (lf 2089183) (lf 2089183))) (node (node (lf 110512261111943) (lf 69826975227999) (lf 8707836061681529323540) (lf 110512261111943)) (node (lf 132504104607919) (lf 819747502097350696) (lf 132504104607919) (lf 132504104607919)) (node (lf 100344827939109294114897932) (lf 8264916056523206393896) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7986798631) (lf 1130517864806744072) (lf 7986798631) (lf 7986798631))) (node (node (lf 14161207443) (lf 3260711) (lf 8781695104366632828964) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 864791188510081078) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 131956429430984) (lf 7896026213243641315372) (lf 131956429430984) (lf 131956429430984)) (node (lf 68726792478797) (lf 13154345028) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1368103) (lf 3539279) (lf 972891881070067792) (lf 1368103)) (node (lf 17114325167) (lf 1117004868713644108) (lf 17114325167) (lf 17114325167)) (node (lf 66526426882121) (lf 8265105211006091182126) (lf 66526426882121) (lf 66526426882121)) (node (lf 13577312605488510992464) (lf 101166882029576) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 1409392645) (lf 135805189939383) (lf 130851279847436) (lf 1409392645)) (node (lf 130303739125925) (lf 3539327) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502125765) (lf 864791188308672528) (lf 119310502125765) (lf 119310502125765)) (node (lf 942147) (lf 9150548940839411433544) (lf 942147) (lf 942147))) (node (node (lf 13624500363) (lf 3260675) (lf 11812388886) (lf 13624500363)) (node (lf 1990835) (lf 1144006675268616232) (lf 1990835) (lf 1990835)) (node (lf 8707800064226900869260) (lf 9371765736944066543656) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66527500755017) (lf 138000521609230) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14429642887) (lf 3522863) (lf 108862791794726) (lf 14429642887)) (node (lf 499763) (lf 1116999922186387510) (lf 499763) (lf 499763)) (node (lf 16443400341) (lf 9298059827641410191404) (lf 16443400341) (lf 16443400341)) (node (lf 139104127639725) (lf 1130533263338471512) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 8486322024707362447522) (lf 3391835) (lf 108864805060676) (lf 8486322024707362447522)) (node (lf 565315) (lf 1135024764781297750) (lf 565315) (lf 565315)) (node (lf 16711885001) (lf 7527136373262611120182) (lf 16711885001) (lf 16711885001)) (node (lf 8892402629997261095088) (lf 12349145096) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 7231862348606289805445) (lf 136905775554793) (lf 8560036925811680657422) (lf 7231862348606289805445)) (node (lf 61026049810447) (lf 107215269134352) (lf 61026049810447) (lf 61026049810447)) (node (lf 119311039013001) (lf 1144019866924613648) (lf 119311039013001) (lf 119311039013001)) (node (lf 8929278100447367282850) (lf 9298167931624653324364) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 94567463469188) (lf 3244301) (lf 134150485868566) (lf 94567463469188)) (node (lf 16443220117) (lf 963864884028997667) (lf 16443220117) (lf 16443220117)) (node (lf 12322920488879407022094) (lf 7896125290236420390952) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 132506789404841) (lf 1130511269750145062) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 156136825651220) (lf 3408193) (lf 972885283463430212) (lf 156136825651220)) (node (lf 1466539) (lf 1080969471201927232) (lf 1466539) (lf 1466539)) (node (lf 65426915254343) (lf 9371954890327439704108) (lf 65426915254343) (lf 65426915254343)) (node (lf 9298226494919463764140) (lf 7305541231908302716936) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 101716705222823) (lf 3309923) (lf 8560262136579375169606) (lf 101716705222823)) (node (lf 112713432342661) (lf 1117024662070427760) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827027) (lf 9298077847537477845046) (lf 1827027) (lf 1827027)) (node (lf 68727597867109) (lf 8560262102494514708488) (lf 68727597867109) (lf 68727597867109)))) (node (node (node (lf 11208351879) (lf 1040507) (lf 792716007721582612) (lf 11208351879)) (node (lf 131403519221903) (lf 131952334995472) (lf 131403519221903) (lf 131403519221903)) (node (lf 15772246155) (lf 1117010363385823248) (lf 15772246155) (lf 15772246155)) (node (lf 16443613413) (lf 9150666047623862812768) (lf 16443613413) (lf 16443613413))) (node (node (lf 9346855575561) (lf 3522841) (lf 7305793448880598712356) (lf 9346855575561)) (node (lf 11437512784544503480342) (lf 864786796906020910) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 62128917192781) (lf 9298239969427482083368) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855486620552901755048) (lf 138005219508342) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1400995) (lf 3293511) (lf 1062968271127281752) (lf 1400995)) (node (lf 16980091053) (lf 1117002666804314179) (lf 16980091053) (lf 16980091053)) (node (lf 135804250415255) (lf 7527136368864564609070) (lf 135804250415255) (lf 135804250415255)) (node (lf 140203907735783) (lf 7674521149379438624776) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 6789194545579406164104) (lf 3457393) (lf 8707908156658962727000) (lf 6789194545579406164104)) (node (lf 127008023044231) (lf 1144052856904466556) (lf 127008023044231) (lf 127008023044231)) (node (lf 16980386013) (lf 9372080996614564446262) (lf 16980386013) (lf 16980386013)) (node (lf 16980549861) (lf 7969633027961332547596) (lf 16980549861) (lf 16980549861))))) (node (node (node (node (lf 1597575) (lf 140204444672231) (lf 12349177868) (lf 1597575)) (node (lf 59926403964965) (lf 3391869) (lf 59926403964965) (lf 59926403964965)) (node (lf 57730333745221) (lf 1116987273641295888) (lf 57730333745221) (lf 57730333745221)) (node (lf 1585320401457348696) (lf 9150666030031676768320) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 900812293645844612) (lf 14093884496544365527102) (lf 792723704437309462) (lf 900812293645844612)) (node (lf 132504104607913) (lf 918826688060915747) (lf 132504104607913) (lf 132504104607913)) (node (lf 130305886871749) (lf 6715398561528040243240) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638257863) (lf 1130534357481406472) (lf 15638257863) (lf 15638257863))) (node (node (lf 172037) (lf 3424553) (lf 882802295128490022) (lf 172037)) (node (lf 12953526455) (lf 918834384642531382) (lf 12953526455) (lf 12953526455)) (node (lf 5839151123) (lf 7379562415175108132908) (lf 5839151123) (lf 5839151123)) (node (lf 68727060930637) (lf 1130531063107223622) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 30239724199943) (lf 3162451) (lf 1108004267937939544) (lf 30239724199943)) (node (lf 175926223028284) (lf 1135019264605519939) (lf 175926223028284) (lf 175926223028284)) (node (lf 6510288969) (lf 9371909855430677545006) (lf 6510288969) (lf 6510288969)) (node (lf 132507192107241) (lf 972874285662797832) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 4630683653) (lf 9150697582724241866934) (lf 82472901722126) (lf 4630683653)) (node (lf 130304007577741) (lf 94568939094032) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107132035271) (lf 1008906378532012048) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990885) (lf 9371954905720602493000) (lf 1990885) (lf 1990885))) (node (node (lf 3020005387) (lf 3350935) (lf 1107986673470193686) (lf 3020005387)) (node (lf 12416606357) (lf 819749701120606252) (lf 12416606357) (lf 12416606357)) (node (lf 7449747531) (lf 8265006128515753967656) (lf 7449747531) (lf 7449747531)) (node (lf 66527500738633) (lf 1130533258775068692) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5972877333) (lf 3359031) (lf 118758396592166) (lf 5972877333)) (node (lf 516139) (lf 1144014371850010678) (lf 516139) (lf 516139)) (node (lf 14564237461) (lf 8855355984270085161004) (lf 14564237461) (lf 14564237461)) (node (lf 132507057823917) (lf 1130533264412213352) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1384489) (lf 3539291) (lf 8781587035567761784900) (lf 1384489)) (node (lf 1614019) (lf 1144031964036055126) (lf 1614019) (lf 1614019)) (node (lf 761939) (lf 9298023804341949300790) (lf 761939) (lf 761939)) (node (lf 1990771) (lf 8560172030501967134728) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4764803079) (lf 136905775325369) (lf 11812323342) (lf 4764803079)) (node (lf 11142328850567594852390) (lf 109964249595920) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7969930299079227113608) (lf 1080973869248479248) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047258181) (lf 9298276018015710412876) (lf 7047258181) (lf 7047258181))) (node (node (lf 918828891447050372) (lf 3244303) (lf 7305658340891777351716) (lf 918828891447050372)) (node (lf 1098981675520901268) (lf 1008900885470511148) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 6510223437) (lf 9298077839840896450600) (lf 6510223437) (lf 6510223437)) (node (lf 136905372803301) (lf 1130534359494672422) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1564823) (lf 3522881) (lf 972886382975057990) (lf 1564823)) (node (lf 1548349) (lf 1135012667535679552) (lf 1548349) (lf 1548349)) (node (lf 47834326425623) (lf 9298276000423524368428) (lf 47834326425623) (lf 47834326425623)) (node (lf 69826572574823) (lf 76974940848136) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 128105521160359) (lf 3228009) (lf 130855172161606) (lf 128105521160359)) (node (lf 13758931077) (lf 1135039060579942512) (lf 13758931077) (lf 13758931077)) (node (lf 2056403) (lf 9150548930943806783542) (lf 2056403) (lf 2056403)) (node (lf 1675407239156768868) (lf 9076842994153359736840) (lf 1675407239156768868) (lf 1675407239156768868)))) (node (node (node (lf 13356032135) (lf 2056435) (lf 8781388850795878055956) (lf 13356032135)) (node (lf 131403384938639) (lf 136347495456784) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551710789) (lf 1117015860944044048) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443547813) (lf 9372081019704308629600) (lf 16443547813) (lf 16443547813))) (node (node (lf 1224988445433233416) (lf 3473693) (lf 8560181053094384680996) (lf 1224988445433233416)) (node (lf 105015777091735) (lf 963865983540641827) (lf 105015777091735) (lf 105015777091735)) (node (lf 53331750363153) (lf 6715398563727063498796) (lf 53331750363153) (lf 53331750363153)) (node (lf 7449976939) (lf 138003206307928) (lf 7449976939) (lf 7449976939))) (node (node (lf 10773348923201055662114) (lf 3424585) (lf 15570698344) (lf 10773348923201055662114)) (node (lf 8523358271) (lf 1135017070347386952) (lf 8523358271) (lf 8523358271)) (node (lf 122609976533143) (lf 9298023799943902789678) (lf 122609976533143) (lf 122609976533143)) (node (lf 140203773452463) (lf 82472499068936) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 8560118009301034123400) (lf 3195253) (lf 129756868477016) (lf 8560118009301034123400)) (node (lf 8486466154191170060422) (lf 900812289282998288) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1826911) (lf 8855337980866691924032) (lf 1826911) (lf 1826911)) (node (lf 66528440377431) (lf 82472767504396) (lf 66528440377431) (lf 66528440377431)))))) (node (node (node (node (node (lf 548871) (lf 69826975260759) (lf 792724803277864972) (lf 548871)) (node (lf 7181033515) (lf 3252619) (lf 9003074085033454960744) (lf 7181033515)) (node (lf 57729259987013) (lf 1116985074618007568) (lf 57729259987013) (lf 57729259987013)) (node (lf 8523604055) (lf 8855355995265201438784) (lf 8523604055) (lf 8523604055))) (node (node (lf 4899020805) (lf 114852565098911132447113276) (lf 936849887495585812) (lf 4899020805)) (node (lf 8781505959783715618958) (lf 139648916504592) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59929625468997) (lf 1144046255204073488) (lf 59929625468997) (lf 59929625468997)) (node (lf 7986815079) (lf 1130481580922486792) (lf 7986815079) (lf 7986815079))) (node (node (lf 1204243) (lf 3227941) (lf 108862657576996) (lf 1204243)) (node (lf 100617327796375) (lf 1080971124630487086) (lf 100617327796375) (lf 100617327796375)) (node (lf 132505178579145) (lf 8855220876281263800364) (lf 132505178579145) (lf 132505178579145)) (node (lf 16040943819) (lf 2056376) (lf 16040943819) (lf 16040943819))) (node (node (lf 95119098552453) (lf 3391821) (lf 16510222454) (lf 95119098552453)) (node (lf 12953575599) (lf 963882481382768716) (lf 12953575599) (lf 12953575599)) (node (lf 9076770979996205891734) (lf 9298059828740921819182) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144046262788341934) (lf 90169080578056) (lf 1144046262788341934) (lf 1144046262788341934)))) (node (node (node (lf 1597587) (lf 136905775308983) (lf 7969930265536739541004) (lf 1597587)) (node (lf 11068532857727317475340) (lf 3539325) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729796874249) (lf 918829986595848208) (lf 57729796874249) (lf 57729796874249)) (node (lf 15101321425) (lf 9372081002112122585152) (lf 15101321425) (lf 15101321425))) (node (node (lf 5033271307) (lf 1148555359906676926) (lf 828753600967917590) (lf 5033271307)) (node (lf 1080969475564863656) (lf 1008898686447255592) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 114912724033677) (lf 9297942731852075089960) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577781959) (lf 138000521592844) (lf 16577781959) (lf 16577781959))) (node (node (lf 5838659603) (lf 3375405) (lf 936849888703545382) (lf 5838659603)) (node (lf 136901614297257) (lf 963877534855512118) (lf 136901614297257) (lf 136901614297257)) (node (lf 16309215443) (lf 9298023798844391161900) (lf 16309215443) (lf 16309215443)) (node (lf 68726792233005) (lf 1130531063778312272) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 88859811120685952352403462) (lf 3408215) (lf 1108016362565845102) (lf 88859811120685952352403462)) (node (lf 12953575609) (lf 1144026468625399884) (lf 12953575609) (lf 12953575609)) (node (lf 14564384969) (lf 9150666020136072118318) (lf 14564384969) (lf 14564384969)) (node (lf 132507191877809) (lf 882806691161735176) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 13221568645) (lf 66528440393817) (lf 7969732108252646506510) (lf 13221568645)) (node (lf 8707655931444491223180) (lf 107214061027344) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311039013061) (lf 900825483422728208) (lf 119311039013061) (lf 119311039013061)) (node (lf 1892547) (lf 9372062992111659581512) (lf 1892547) (lf 1892547))) (node (node (lf 42334217707533) (lf 3547567) (lf 114359276273686) (lf 42334217707533)) (node (lf 12685090981) (lf 900814488306286627) (lf 12685090981) (lf 12685090981)) (node (lf 7449747471) (lf 7527172394363048755240) (lf 7449747471) (lf 7449747471)) (node (lf 66527500509225) (lf 16845553686) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 153937533648916) (lf 3522871) (lf 114361558761552) (lf 153937533648916)) (node (lf 1564861) (lf 918839882200670272) (lf 1564861) (lf 1564861)) (node (lf 1098999269854691524) (lf 8855401020266358947884) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 139104127590573) (lf 1130537662861443182) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1333088032240467976) (lf 3473761) (lf 8707908145663846449220) (lf 1333088032240467976)) (node (lf 11953940561512800755778) (lf 1135030262339436640) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1007711) (lf 9150485880549023481910) (lf 1007711) (lf 1007711)) (node (lf 16577896691) (lf 8560181037701221892104) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4764917767) (lf 1121531563521933496) (lf 9076734911060837531662) (lf 4764917767)) (node (lf 97318524510375) (lf 117653515821072) (lf 97318524510375) (lf 97318524510375)) (node (lf 1663051) (lf 1008918473160097808) (lf 1663051) (lf 1663051)) (node (lf 7852564549) (lf 9371954913417183887446) (lf 7852564549) (lf 7852564549))) (node (node (lf 3154255887) (lf 3490065) (lf 891809494249029668) (lf 3154255887)) (node (lf 30239992635415) (lf 1116987273641484332) (lf 30239992635415) (lf 30239992635415)) (node (lf 5436416017) (lf 9298122875837170237480) (lf 5436416017) (lf 5436416017)) (node (lf 128108474212521) (lf 138001998282822) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1335331) (lf 3260741) (lf 1044949474571255888) (lf 1335331)) (node (lf 8389107757) (lf 918844288233209928) (lf 8389107757) (lf 8389107757)) (node (lf 103367511432038939215151126) (lf 7896026214343152943150) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523735147) (lf 8707502788712033533960) (lf 8523735147) (lf 8523735147))) (node (node (lf 101716168319113) (lf 3195245) (lf 118761215164496) (lf 101716168319113)) (node (lf 4899528711) (lf 1135043453861691459) (lf 4899528711) (lf 4899528711)) (node (lf 8389402717) (lf 9298167919530025418806) (lf 8389402717) (lf 8389402717)) (node (lf 139104933028069) (lf 130851011411976) (lf 139104933028069) (lf 139104933028069))))) (node (node (node (node (lf 1138821) (lf 69826975162423) (lf 936845488912203788) (lf 1138821)) (node (lf 15772000427) (lf 3424633) (lf 135255768875116) (lf 15772000427)) (node (lf 44535120453641) (lf 819749693805658128) (lf 44535120453641) (lf 44535120453641)) (node (lf 1843423) (lf 8855401031261475225664) (lf 1843423) (lf 1843423))) (node (node (lf 40134926016521) (lf 1139548160517701820) (lf 108861583835156) (lf 40134926016521)) (node (lf 132503030849709) (lf 774711499381112872) (lf 132503030849709) (lf 132503030849709)) (node (lf 100344827885064449117683724) (lf 7379472340983537303592) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449927751) (lf 138001058430984) (lf 7449927751) (lf 7449927751))) (node (node (lf 5570224147) (lf 3162407) (lf 8781623046772594769956) (lf 5570224147)) (node (lf 135801968320663) (lf 1144009973803499566) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159329734856) (lf 7084369473998944649260) (lf 123159329734856) (lf 123159329734856)) (node (lf 1941613) (lf 1130533261996294212) (lf 1941613) (lf 1941613))) (node (node (lf 15369347237) (lf 3359055) (lf 972886383511928902) (lf 15369347237)) (node (lf 1564855) (lf 1080976071694614604) (lf 1564855) (lf 1564855)) (node (lf 53332287348809) (lf 9150503890549486485550) (lf 53332287348809) (lf 53332287348809)) (node (lf 62129856946257) (lf 7969741112153366380552) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 1409359877) (lf 140204310323415) (lf 118756651761676) (lf 1409359877)) (node (lf 97318390292621) (lf 3441023) (lf 97318390292621) (lf 97318390292621)) (node (lf 99135754527527676485877768) (lf 1116988373152940048) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1013431976714764496) (lf 9298077857433082495048) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13624254603) (lf 3195139) (lf 936845489583292438) (lf 13624254603)) (node (lf 11289920813158002606098) (lf 1116985074618228776) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 130305886822541) (lf 7896026211044618059816) (lf 130305886822541) (lf 130305886822541)) (node (lf 1908841) (lf 1130533258238197772) (lf 1908841) (lf 1908841))) (node (node (lf 12282159251) (lf 3408175) (lf 1071957877524906022) (lf 12282159251)) (node (lf 136902151184553) (lf 1080971125167358006) (lf 136902151184553) (lf 136902151184553)) (node (lf 14564352149) (lf 8265042159511796252716) (lf 14564352149) (lf 14564352149)) (node (lf 132507057873101) (lf 1130538760359821392) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 100617059360903) (lf 3539287) (lf 7674737355146901635140) (lf 100617059360903)) (node (lf 12953526449) (lf 1117010366271782998) (lf 12953526449) (lf 12953526449)) (node (lf 136903762043081) (lf 9372062977818008420398) (lf 136903762043081) (lf 136903762043081)) (node (lf 132506789224625) (lf 1044936277747367944) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 11074183301) (lf 1693419988264583256) (lf 9076536752677232869390) (lf 11074183301)) (node (lf 1433647) (lf 107214597963792) (lf 1433647) (lf 1433647)) (node (lf 119310502109321) (lf 1080969471201902608) (lf 119310502109321) (lf 119310502109321)) (node (lf 1925283) (lf 9298122895628379537484) (lf 1925283) (lf 1925283))) (node (node (lf 81000834017446539126980612) (lf 3326217) (lf 127553416003606) (lf 81000834017446539126980612)) (node (lf 16443187365) (lf 918828892922937388) (lf 16443187365) (lf 16443187365)) (node (lf 12322848423588385046542) (lf 9150485872852442087464) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 108807751456828358694338600) (lf 16845668388) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 6241296397) (lf 3522875) (lf 1507504) (lf 6241296397)) (node (lf 1564851) (lf 963877535526600768) (lf 1564851) (lf 1564851)) (node (lf 1098999269451923604) (lf 8855446056262632734764) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 9298240007368016167084) (lf 16846340214) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 97318121824421) (lf 3162467) (lf 8560226107782356140102) (lf 97318121824421)) (node (lf 11953940561512599404548) (lf 1117024657037197347) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1810643) (lf 8265060179407863906358) (lf 1810643) (lf 1810643)) (node (lf 9224480056519836713138) (lf 8707800026287440527368) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 11208302727) (lf 1121530463204868280) (lf 8707908115977032499214) (lf 11208302727)) (node (lf 97318524477583) (lf 123151745310736) (lf 97318524477583) (lf 97318524477583)) (node (lf 614411) (lf 1144026463994478608) (lf 614411) (lf 614411)) (node (lf 16443580645) (lf 9298276023513268551766) (lf 16443580645) (lf 16443580645))) (node (node (lf 11745222795) (lf 3424537) (lf 891813892295540772) (lf 11745222795)) (node (lf 11437512784544503578662) (lf 1144008874291871788) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53331750395977) (lf 9298167911833444024360) (lf 53331750395977) (lf 53331750395977)) (node (lf 136904835670185) (lf 138004548419692) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 417827) (lf 3211591) (lf 1107999869354557520) (lf 417827)) (node (lf 16980123837) (lf 1008916280780783688) (lf 16980123837) (lf 16980123837)) (node (lf 135804250415315) (lf 9297978763947629002798) (lf 135804250415315) (lf 135804250415315)) (node (lf 8523735087) (lf 8707529810309797806088) (lf 8523735087) (lf 8523735087))) (node (node (lf 128105521225897) (lf 3285391) (lf 9003083079038570184784) (lf 128105521225897)) (node (lf 127008023060679) (lf 1144050657881211000) (lf 127008023060679) (lf 127008023060679)) (node (lf 1024093) (lf 9372026953419035902006) (lf 1024093) (lf 1024093)) (node (lf 16712114405) (lf 792711609138135052) (lf 16712114405) (lf 16712114405))))) (node (node (node (node (lf 1138823) (lf 140204444672243) (lf 1107982274752593932) (lf 1138823)) (node (lf 8633859947400709554314) (lf 3187075) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852101) (lf 963864884028997648) (lf 48933703852101) (lf 48933703852101)) (node (lf 1843297) (lf 9150593972437638709312) (lf 1843297) (lf 1843297))) (node (node (lf 110512261111941) (lf 14093884496544902529118) (lf 118757188632596) (lf 110512261111941)) (node (lf 106114751766697) (lf 864783498371137576) (lf 106114751766697) (lf 106114751766697)) (node (lf 114912724082885) (lf 9150359772062875484200) (lf 114912724082885) (lf 114912724082885)) (node (lf 6912794663) (lf 1130522262853320712) (lf 6912794663) (lf 6912794663))) (node (node (lf 945853788350218387) (lf 3309863) (lf 127554355527716) (lf 945853788350218387)) (node (lf 9076626847213796245654) (lf 878307492667850806) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1080987069898653896) (lf 8264961094718503436332) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 68726792478765) (lf 16845930564) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 30239724216359) (lf 3211601) (lf 1044949475108126800) (lf 30239724216359)) (node (lf 2089151) (lf 1117004865827602499) (lf 2089151) (lf 2089151)) (node (lf 5973401673) (lf 8855401021365870575662) (lf 5973401673) (lf 5973401673)) (node (lf 1657386792662171728) (lf 882802293115224072) (lf 1657386792662171728) (lf 1657386792662171728)))) (node (node (node (lf 2483134469) (lf 9372063017957968363734) (lf 135249326424076) (lf 2483134469)) (node (lf 97318390243469) (lf 112163272884259) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595147973) (lf 900819985864507408) (lf 128106595147973) (lf 128106595147973)) (node (lf 106994141370981130044981282) (lf 9298122893429356281928) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 909820592747806859) (lf 3293443) (lf 891813891356016662) (lf 909820592747806859)) (node (lf 12282388627) (lf 1144006672785104936) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132620) (lf 7379562412976084877352) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66527500754985) (lf 16845488142) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14429905047) (lf 3277107) (lf 8560226090190170095654) (lf 14429905047)) (node (lf 499755) (lf 1135007172595253302) (lf 499755) (lf 499755)) (node (lf 16443482329) (lf 9371846803936382615596) (lf 16443482329) (lf 16443482329)) (node (lf 130307900154029) (lf 1130534362850115672) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 8486285992611741450374) (lf 3440987) (lf 7969930296323065118788) (lf 8486285992611741450374)) (node (lf 581699) (lf 1135024762163740739) (lf 581699) (lf 581699)) (node (lf 136904298930377) (lf 7896071254737473241142) (lf 136904298930377) (lf 136904298930377)) (node (lf 1085498367919390896) (lf 7305793433487435923464) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 1105927) (lf 136905775554745) (lf 936845489046421518) (lf 1105927)) (node (lf 34637770711055) (lf 109955994902544) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107132035209) (lf 918844280247222288) (lf 128107132035209) (lf 128107132035209)) (node (lf 1876069) (lf 9150666036628746534988) (lf 1876069) (lf 1876069))) (node (node (lf 112159649513604) (lf 3293453) (lf 135249997512726) (lf 112159649513604)) (node (lf 16443023509) (lf 963864889196724268) (lf 16443023509) (lf 16443023509)) (node (lf 12322920488879004368910) (lf 8265060171711282511912) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 136904835915977) (lf 1130512369261789222) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 156136825651212) (lf 3440961) (lf 1044942877501489220) (lf 156136825651212)) (node (lf 2056371) (lf 1116998271643877440) (lf 2056371) (lf 2056371)) (node (lf 48934106488855) (lf 9150666019036560490540) (lf 48934106488855) (lf 48934106488855)) (node (lf 9298240007367613317292) (lf 7674476113383164837896) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 97318121824393) (lf 3342691) (lf 118760544075846) (lf 97318121824393)) (node (lf 15369576645) (lf 1135039055815114787) (lf 15369576645) (lf 15369576645)) (node (lf 1827019) (lf 9371864823832450269238) (lf 1827019) (lf 1827019)) (node (lf 1675407239156768882) (lf 8707836055084459556872) (lf 1675407239156768882) (lf 1675407239156768882)))) (node (node (node (lf 13355835527) (lf 1007723) (lf 7674521155976508391444) (lf 13355835527)) (node (lf 96218744414351) (lf 131948912074768) (lf 96218744414351) (lf 96218744414351)) (node (lf 1053954476615417994) (lf 1135024762163740688) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906676933) (lf 9298240000213807661152) (lf 15906676933) (lf 15906676933))) (node (node (lf 44531361898509) (lf 3375389) (lf 7969876235535350530084) (lf 44531361898509)) (node (lf 101717107957927) (lf 900815587818102830) (lf 101717107957927) (lf 101717107957927)) (node (lf 53331750395921) (lf 9372026945722454507560) (lf 53331750395921) (lf 53331750395921)) (node (lf 9150634525732254580904) (lf 2056368) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1466531) (lf 3342663) (lf 14496956504) (lf 1466531)) (node (lf 1564735) (lf 1117002671837872200) (lf 1564735) (lf 1564735)) (node (lf 135804116164807) (lf 7896071250339426730030) (lf 135804116164807) (lf 135804116164807)) (node (lf 132507192058031) (lf 8559964864919107715080) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 8560118009301034123428) (lf 3482023) (lf 127557845188696) (lf 8560118009301034123428)) (node (lf 1035945575462789314) (lf 774711497837576208) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1810637) (lf 7527172407557188288576) (lf 1810637) (lf 1810637)) (node (lf 2072821) (lf 78074720927756) (lf 2072821) (lf 2072821))))) (node (node (node (node (lf 1204363) (lf 140204444672215) (lf 7969876222341210996748) (lf 1204363)) (node (lf 59926403964941) (lf 3416479) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933166948361) (lf 1135001672419213328) (lf 48933166948361) (lf 48933166948361)) (node (lf 1585320401457348688) (lf 9298239982621621616704) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 109962438189190) (lf 115457101795695841518534718) (lf 828752501456273430) (lf 109962438189190)) (node (lf 864788446912544936) (lf 918841537642201128) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 112713566560397) (lf 7379481348182792060968) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257831) (lf 1130537656016338952) (lf 15638257831) (lf 15638257831))) (node (node (lf 1220755) (lf 3457321) (lf 936845490657034278) (lf 1220755)) (node (lf 12416639145) (lf 918841538581725238) (lf 12416639145) (lf 12416639145)) (node (lf 12470512451469747699730) (lf 7527136367765052981292) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727060930605) (lf 1130533262130511942) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 56628540203047) (lf 3277139) (lf 14497022040) (lf 56628540203047)) (node (lf 175926223028284) (lf 1135019269370642508) (lf 175926223028284) (lf 175926223028284)) (node (lf 8120967257) (lf 8855446057362144362542) (lf 8120967257) (lf 8120967257)) (node (lf 132507192107217) (lf 1044931879700856840) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 4630814725) (lf 9372063017957162926262) (lf 6125057700878335901710) (lf 4630814725)) (node (lf 130304812884133) (lf 94562496643088) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455614601) (lf 1080963973643681808) (lf 114912455614601) (lf 114912455614601)) (node (lf 1876163) (lf 9150666034429723279432) (lf 1876163) (lf 1876163))) (node (node (lf 5167489035) (lf 3416479) (lf 12349259798) (lf 5167489035)) (node (lf 16443187379) (lf 819749694678155308) (lf 16443187379) (lf 16443187379)) (node (lf 5436432399) (lf 8855301938875533361192) (lf 5436432399) (lf 5436432399)) (node (lf 57731139051561) (lf 16845537300) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 5972877321) (lf 3408183) (lf 8707908129171172032550) (lf 5972877321)) (node (lf 1007679) (lf 1144014369366499382) (lf 1007679) (lf 1007679)) (node (lf 16443449493) (lf 9150503889449974857772) (lf 16443449493) (lf 16443449493)) (node (lf 139104396091597) (lf 16846225512) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 22542605918217) (lf 3318163) (lf 114362363281476) (lf 22542605918217)) (node (lf 1630403) (lf 1144031961552699459) (lf 1630403) (lf 1630403)) (node (lf 761931) (lf 7527172402059630149686) (lf 761931) (lf 761931)) (node (lf 7986913395) (lf 8707745983091911983112) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1543626759) (lf 136905641238745) (lf 12349194254) (lf 1543626759)) (node (lf 11142328842320922066958) (lf 112155286593552) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8560226109437932765320) (lf 1117002666804314128) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047258149) (lf 9372062994310682837068) (lf 7047258149) (lf 7047258149))) (node (node (lf 112161729912964) (lf 3375377) (lf 7969741127546529169444) (lf 112161729912964)) (node (lf 1098979476094877844) (lf 1008900880973979692) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 7583965261) (lf 9371864816135868874792) (lf 7583965261) (lf 7583965261)) (node (lf 132506789388489) (lf 1130537658029604902) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1826959) (lf 3547567) (lf 1044943977013116998) (lf 1826959)) (node (lf 4362575917) (lf 1144019869408149568) (lf 4362575917) (lf 4362575917)) (node (lf 65426781003799) (lf 9372062976718496792620) (lf 65426781003799) (lf 65426781003799)) (node (lf 62129856897071) (lf 6051171642093026263048) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 128104447402121) (lf 3309929) (lf 134153707094086) (lf 128104447402121)) (node (lf 15369543813) (lf 1144046257687216240) (lf 15369543813) (lf 15369543813)) (node (lf 2056395) (lf 9298122883533751631926) (lf 2056395) (lf 2056395)) (node (lf 16712114419) (lf 127552476479496) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 1122313) (lf 2056427) (lf 792724803814735892) (lf 1122313)) (node (lf 7010555477762724118670) (lf 138546786885648) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 51132727140421) (lf 1135030259721961488) (lf 51132727140421) (lf 51132727140421)) (node (lf 15369543845) (lf 9298276037806919712880) (lf 15369543845) (lf 15369543845))) (node (node (lf 10035389073414974177288) (lf 3490077) (lf 8707755005684329529380) (lf 10035389073414974177288)) (node (lf 135802505339063) (lf 963865983540813870) (lf 135802505339063) (lf 135802505339063)) (node (lf 62127843385361) (lf 7379481350381815316524) (lf 62127843385361) (lf 62127843385361)) (node (lf 109412288176133265261412394) (lf 138004548485228) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 88255274378863047984037892) (lf 3457353) (lf 1071986465498316908) (lf 88255274378863047984037892)) (node (lf 4228309039) (lf 1144024264971190307) (lf 4228309039) (lf 4228309039)) (node (lf 135804116066455) (lf 7527172397661583638574) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144046262788374758) (lf 792723703497785352) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 8560118009301034107016) (lf 3228021) (lf 130856380121176) (lf 8560118009301034107016)) (node (lf 1035945575395639430) (lf 918826688060915728) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6510338135) (lf 9150485886046581620800) (lf 6510338135) (lf 6510338135)) (node (lf 69827109511255) (lf 792723703766220812) (lf 69827109511255) (lf 69827109511255)))))) (node (node (node (node (node (lf 548875) (lf 69826975260727) (lf 828753600296828940) (lf 548875)) (node (lf 90068884478223274941366282) (lf 3277175) (lf 134155988795496) (lf 90068884478223274941366282)) (node (lf 40136939708425) (lf 1134999473395925008) (lf 40136939708425) (lf 40136939708425)) (node (lf 1040479) (lf 9150503900445091135552) (lf 1040479) (lf 1040479))) (node (node (lf 40134925950981) (lf 1139548161054703836) (lf 972878684514615316) (lf 40134925950981)) (node (lf 8781505959233624260750) (lf 139646432993296) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928551661581) (lf 1135043453861691408) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047274567) (lf 1130485978969063432) (lf 7047274567) (lf 7047274567))) (node (node (lf 1543675923) (lf 3260709) (lf 114360215797796) (lf 1543675923)) (node (lf 135801968418983) (lf 1116988373153112110) (lf 135801968418983) (lf 135801968418983)) (node (lf 132506252353741) (lf 9150368781461153497132) (lf 132506252353741) (lf 132506252353741)) (node (lf 16040943787) (lf 1130512371275055172) (lf 16040943787) (lf 16040943787))) (node (node (lf 11342749829) (lf 3457357) (lf 936856486981271620) (lf 11342749829)) (node (lf 1581247) (lf 963882476215304259) (lf 1581247) (lf 1581247)) (node (lf 9076798002144061472918) (lf 9371846805035894243374) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1144045712696983726) (lf 792724803009429512) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 7158066364012550996100) (lf 140204310421719) (lf 8560226075896518934540) (lf 7158066364012550996100)) (node (lf 11068532865973856059404) (lf 3359103) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57730333745161) (lf 963865983540641808) (lf 57730333745161) (lf 57730333745161)) (node (lf 15101305049) (lf 7896125307828606435400) (lf 15101305049) (lf 15101305049))) (node (node (lf 9814001136676590682123) (lf 9408965512754617893054) (lf 9076545764274534137878) (lf 9814001136676590682123)) (node (lf 1466419) (lf 1008898681950724136) (lf 1466419) (lf 1466419)) (node (lf 130306155323533) (lf 9371729708147047514152) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577781927) (lf 138001058463756) (lf 16577781927) (lf 16577781927))) (node (node (lf 3691175943) (lf 3391789) (lf 972878685722574886) (lf 3691175943)) (node (lf 12953526441) (lf 1008906383028650038) (lf 12953526441) (lf 12953526441)) (node (lf 14430134419) (lf 9371810775139363586092) (lf 14430134419) (lf 14430134419)) (node (lf 110016382146554406048989228) (lf 1130533262801600592) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 100617059377319) (lf 3424599) (lf 15973417070) (lf 100617059377319)) (node (lf 12953575601) (lf 1008923977362178134) (lf 12953575601) (lf 12953575601)) (node (lf 16711885015) (lf 9298239972726016966702) (lf 16711885015) (lf 16711885015)) (node (lf 132507057856721) (lf 891813890416492552) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 10000375941) (lf 66528440295513) (lf 8560027918612425900046) (lf 10000375941)) (node (lf 8707709976289488486540) (lf 100059182293008) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107132035269) (lf 918839882200645648) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892515) (lf 9372081006510169096264) (lf 1892515) (lf 1892515))) (node (node (lf 3020005381) (lf 3178761) (lf 8707836062781040951318) (lf 3020005381)) (node (lf 12685090965) (lf 900814494413422636) (lf 12685090965) (lf 12685090965)) (node (lf 5033746447) (lf 7896107275837910876200) (lf 5033746447) (lf 5033746447)) (node (lf 108807751488355205487820872) (lf 138000521789476) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 153937533648904) (lf 3359035) (lf 118759605272664) (lf 153937533648904)) (node (lf 1548467) (lf 918841539252813888) (lf 1548467) (lf 1548467)) (node (lf 990910679371776148) (lf 9150548925446248644652) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 130307497500845) (lf 1130538762373087342) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1333122667058085924) (lf 3490145) (lf 127556503011396) (lf 1333122667058085924)) (node (lf 11953832472922519257092) (lf 1135030264486920288) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 680011) (lf 9298059833138968330294) (lf 680011) (lf 680011)) (node (lf 16443662515) (lf 108860778528776) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4765048839) (lf 1121531563521802424) (lf 114358739402766) (lf 4765048839)) (node (lf 97318524510351) (lf 117658683621392) (lf 97318524510351) (lf 97318524510351)) (node (lf 630859) (lf 1080976068271767568) (lf 630859) (lf 630859)) (node (lf 7852564517) (lf 9150666042126304673878) (lf 7852564517) (lf 7852564517))) (node (node (lf 3154239499) (lf 3522833) (lf 972874287541846052) (lf 3154239499)) (node (lf 65424633258023) (lf 1135001675037114412) (lf 65424633258023) (lf 65424633258023)) (node (lf 7584096337) (lf 9371909852132142661672) (lf 7584096337) (lf 7584096337)) (node (lf 136905372803273) (lf 138002669371472) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 303139) (lf 3293509) (lf 1062963873080770640) (lf 303139)) (node (lf 1024061) (lf 963880282359513160) (lf 1024061) (lf 1024061)) (node (lf 103367511405016791359471638) (lf 8264961095818015064110) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7449960495) (lf 8781289765007005958152) (lf 7449960495) (lf 7449960495))) (node (node (lf 128105521160357) (lf 3244397) (lf 8707908152260916215888) (lf 128105521160357)) (node (lf 6912925767) (lf 1135043458626453624) (lf 6912925767) (lf 6912925767)) (node (lf 794717) (lf 9371954895824997842998) (lf 794717) (lf 794717)) (node (lf 16980582645) (lf 134149546344456) (lf 16980582645) (lf 16980582645))))) (node (node (node (node (lf 1204357) (lf 69826975031351) (lf 972874285931233292) (lf 1204357)) (node (lf 11745452171) (lf 3449251) (lf 135255903092846) (lf 11745452171)) (node (lf 57730333745223) (lf 864785690750451728) (lf 57730333745223) (lf 57730333745223)) (node (lf 17114587351) (lf 9150548936441364922432) (lf 17114587351) (lf 17114587351))) (node (node (lf 4899282953) (lf 9335178535360133824700) (lf 7969930269934786052116) (lf 4899282953)) (node (lf 106114751783081) (lf 878296496611885096) (lf 106114751783081) (lf 106114751783081)) (node (lf 100344827939109294114947084) (lf 7527046293573482151976) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927719) (lf 1130511267736879112) (lf 7449927719) (lf 7449927719))) (node (node (lf 10134659219) (lf 3211559) (lf 118758262374436) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 1144009971319988270) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 131955422757064) (lf 7379517379178834346028) (lf 131955422757064) (lf 131955422757064)) (node (lf 68727060930667) (lf 1130537660042870852) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 15369281669) (lf 3408207) (lf 1107994372333289542) (lf 15369281669)) (node (lf 17114325175) (lf 1080976068271767619) (lf 17114325175) (lf 17114325175)) (node (lf 66526963769431) (lf 9298077843139431333934) (lf 66526963769431) (lf 66526963769431)) (node (lf 62129856913489) (lf 8707610875103090622472) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 2483101701) (lf 140204310323383) (lf 8707908114877520871436) (lf 2483101701)) (node (lf 130304007577771) (lf 3473791) (lf 130304007577771) (lf 130304007577771)) (node (lf 99135754527527676485861384) (lf 1135002771930857488) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 942181) (lf 9371864833728054919240) (lf 942181) (lf 942181))) (node (node (lf 11476787339) (lf 3219847) (lf 972874286602321942) (lf 11476787339)) (node (lf 1499315) (lf 1134999476013858856) (lf 1499315) (lf 1499315)) (node (lf 8707854109071898132676) (lf 8264961092519480180776) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66528037642343) (lf 16845471756) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14429642899) (lf 3457327) (lf 12349390886) (lf 14429642899)) (node (lf 1116998273120780456) (lf 1116992774085738550) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16443400389) (lf 8855337969871575646252) (lf 16443400389) (lf 16443400389)) (node (lf 132507057873069) (lf 16846028880) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 127005875364007) (lf 3211609) (lf 7969885260326791331908) (lf 127005875364007)) (node (lf 869299194305118384) (lf 1117010363385823299) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101272265) (lf 9372080992216517935150) (lf 15101272265) (lf 15101272265)) (node (lf 1085498367919587536) (lf 1062950676256882696) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 13221666949) (lf 1693419988264484952) (lf 90169483231246) (lf 13221666949)) (node (lf 25841409253391) (lf 105564055535632) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595131529) (lf 1116998268757737488) (lf 128106595131529) (lf 128106595131529)) (node (lf 1990851) (lf 9371909871923351961676) (lf 1990851) (lf 1990851))) (node (node (lf 112711552835723) (lf 3358987) (lf 129752439291926) (lf 112711552835723)) (node (lf 16443187349) (lf 918828887084392492) (lf 16443187349) (lf 16443187349)) (node (lf 12322920481182422974478) (lf 9298059825442386935848) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 136905372803303) (lf 138000521805862) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 156134677839884) (lf 3350935) (lf 891820490170613828) (lf 156134677839884)) (node (lf 1564843) (lf 1008911880586788928) (lf 1564843) (lf 1564843)) (node (lf 1098999269854576788) (lf 9150593961442522431532) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 8855504637150434525356) (lf 792710509358055432) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 101716168335525) (lf 3228003) (lf 8707800060372300988486) (lf 101716168335525)) (node (lf 13758963909) (lf 1117024659922944112) (lf 13758963909) (lf 13758963909)) (node (lf 1810635) (lf 8855355989767643299894) (lf 1810635) (lf 1810635)) (node (lf 2007157) (lf 9076734907762302648328) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13355786375) (lf 2056315) (lf 130851414065166) (lf 13355786375)) (node (lf 131403519221927) (lf 123158389325840) (lf 131403519221927) (lf 131403519221927)) (node (lf 15772262603) (lf 1008923970718318608) (lf 15772262603) (lf 15772262603)) (node (lf 15638241477) (lf 9372062999808240975958) (lf 15638241477) (lf 15638241477))) (node (node (lf 11745222791) (lf 3473689) (lf 972878685588357156) (lf 11745222791)) (node (lf 11437512784544503578646) (lf 1144008871808360492) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 62127843418185) (lf 9371954888128416448552) (lf 62127843418185) (lf 62127843418185)) (node (lf 9150666052579048063176) (lf 138004682637422) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1351843) (lf 3227975) (lf 13960085584) (lf 1351843)) (node (lf 1548461) (lf 1080973869248479299) (lf 1548461) (lf 1548461)) (node (lf 135804250415303) (lf 9371765740242601426990) (lf 135804250415303) (lf 135804250415303)) (node (lf 140203907735787) (lf 81372987424776) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 128104984289417) (lf 3375473) (lf 130855843250256) (lf 128104984289417)) (node (lf 118210990497927) (lf 1144052854756982908) (lf 118210990497927) (lf 118210990497927)) (node (lf 1843421) (lf 9298276005921082507318) (lf 1843421) (lf 1843421)) (node (lf 2040053) (lf 828740406157099020) (lf 2040053) (lf 2040053))))) (node (node (node (node (lf 1204359) (lf 136905775538391) (lf 11812306956) (lf 1204359)) (node (lf 1417261) (lf 3219847) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 1008900880973791248) (lf 57729796874309) (lf 57729796874309)) (node (lf 12986944728738600517712) (lf 9298167925027583557696) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92368171745412) (lf 14093884496544902529086) (lf 8707908119275567382548) (lf 92368171745412)) (node (lf 132503030833321) (lf 900812295390167080) (lf 132503030833321) (lf 132503030833321)) (node (lf 130306155323595) (lf 9297933724652820332584) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040927463) (lf 1130531058946473992) (lf 16040927463) (lf 16040927463))) (node (node (lf 1220629) (lf 3326247) (lf 9076870031144286797860) (lf 1220629)) (node (lf 9076653869361651826838) (lf 900819985864613942) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728595) (lf 8855256905078282829868) (lf 1728595) (lf 1728595)) (node (lf 68727060930661) (lf 1130517868967493702) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 30239321546759) (lf 3244369) (lf 13960151120) (lf 30239321546759)) (node (lf 1581121) (lf 1117004870861127756) (lf 1581121) (lf 1581121)) (node (lf 8120901719) (lf 9150548926545760272430) (lf 8120901719) (lf 8120901719)) (node (lf 1657386792662138960) (lf 891809492369981448) (lf 1657386792662138960) (lf 1657386792662138960)))) (node (node (node (lf 4630618117) (lf 9372063017957968363702) (lf 6051198666989325418510) (lf 4630618117)) (node (lf 130304007577765) (lf 136350381572163) (lf 130304007577765) (lf 130304007577765)) (node (lf 110514274869385) (lf 918834384642424848) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892581) (lf 9371909869724328706120) (lf 1892581) (lf 1892581))) (node (node (lf 1155085) (lf 3318163) (lf 936849887629803542) (lf 1155085)) (node (lf 16308953267) (lf 1144021519011135528) (lf 16308953267) (lf 16308953267)) (node (lf 8707854107422429315212) (lf 7527136365566029725736) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66528037642341) (lf 138000521658388) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 963870385950048390) (lf 3309875) (lf 8560262118987189125158) (lf 963870385950048390)) (node (lf 1007677) (lf 1135007169977540662) (lf 1007677) (lf 1007677)) (node (lf 14832836757) (lf 7896125292435443646508) (lf 14832836757) (lf 14832836757)) (node (lf 139104396091621) (lf 14496522328) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 8486322021408760414342) (lf 3473755) (lf 8560226106682844512324) (lf 8486322021408760414342)) (node (lf 614467) (lf 1135024766928781398) (lf 614467) (lf 614467)) (node (lf 1117015867454570696) (lf 8265006136212335362102) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1085498367650955440) (lf 7674728314962298044424) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 1006706695) (lf 136905775456473) (lf 972874286065451022) (lf 1006706695)) (node (lf 61026049777679) (lf 109962102112272) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906121) (lf 963880277192015888) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315726437) (lf 9298239989218691383372) (lf 7315726437) (lf 7315726437))) (node (node (lf 918828891447050372) (lf 3162383) (lf 792724804888477732) (lf 918828891447050372)) (node (lf 846777896962130068) (lf 963864884029186092) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1712209) (lf 8855355982071061905448) (lf 1712209) (lf 1712209)) (node (lf 136904835915945) (lf 1130517866820010022) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1279072875734794252) (lf 3473729) (lf 13154779204) (lf 1279072875734794252)) (node (lf 2056363) (lf 1116998268757762112) (lf 2056363) (lf 2056363)) (node (lf 65426915254295) (lf 9298239971626505338924) (lf 65426915254295) (lf 65426915254295)) (node (lf 1957999) (lf 7969624018563054534664) (lf 1957999) (lf 1957999))) (node (node (lf 128104984289447) (lf 3178857) (lf 127556637229126) (lf 128104984289447)) (node (lf 13490495621) (lf 1135039058432458864) (lf 13490495621) (lf 13490495621)) (node (lf 2056415) (lf 8265105215404137693238) (lf 2056415) (lf 2056415)) (node (lf 1675405039932162148) (lf 118756383326216) (lf 1675405039932162148) (lf 1675405039932162148)))) (node (node (node (lf 11208417415) (lf 2072827) (lf 82473304375316) (lf 11208417415)) (node (lf 131403384971431) (lf 131954482479120) (lf 131403384971431) (lf 131403384971431)) (node (lf 1679437) (lf 1144031961552699408) (lf 1679437) (lf 1679437)) (node (lf 15906676901) (lf 9372026976508780085344) (lf 15906676901) (lf 15906676901))) (node (node (lf 44531361898505) (lf 3391773) (lf 8781532974780047196196) (lf 44531361898505)) (node (lf 135802102669491) (lf 900827139535339566) (lf 135802102669491) (lf 135802102669491)) (node (lf 62127843418129) (lf 9372062974519473537064) (lf 62127843418129) (lf 62127843418129)) (node (lf 9150666052579047833768) (lf 138001864130628) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1351717) (lf 3375433) (lf 1062977067220303976) (lf 1351717)) (node (lf 4362592311) (lf 1135017068199903304) (lf 4362592311) (lf 4362592311)) (node (lf 118211661586583) (lf 8265006131814288850990) (lf 118211661586583) (lf 118211661586583)) (node (lf 140203907735727) (lf 8707538817509052563464) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 8560081976655523119240) (lf 3539313) (lf 8781713147352444665944) (lf 8560081976655523119240)) (node (lf 963880284776317062) (lf 783718697226534928) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2072797) (lf 7896107289032050409536) (lf 2072797) (lf 2072797)) (node (lf 2007269) (lf 792716007184711692) (lf 2007269) (lf 2007269))))) (node (node (node (node (lf 1335435) (lf 140204444672183) (lf 107761535320076) (lf 1335435)) (node (lf 59926403915789) (lf 3441021) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 1144008871808172048) (lf 57729259970569) (lf 57729259970569)) (node (lf 1585320401457315920) (lf 9372026958916594040896) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 109962438189188) (lf 1148555360443678942) (lf 7305649325995941199894) (lf 109962438189188)) (node (lf 1080961229026328744) (lf 963862685005709347) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 130305886871693) (lf 7895990182247599030312) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577847527) (lf 1130538755527983112) (lf 16577847527) (lf 16577847527))) (node (node (lf 1220741) (lf 3506473) (lf 1044931881714122790) (lf 1220741)) (node (lf 16711622839) (lf 963870381587218467) (lf 16711622839) (lf 16711622839)) (node (lf 1761491) (lf 7896071249239915102252) (lf 1761491) (lf 1761491)) (node (lf 62129722466349) (lf 1130537660177088582) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 88858040197222780681601030) (lf 3293523) (lf 1062977067757174888) (lf 88858040197222780681601030)) (node (lf 175926223028284) (lf 1144026463994478627) (lf 175926223028284) (lf 175926223028284)) (node (lf 8120901705) (lf 9150593962542034059310) (lf 8120901705) (lf 8120901705)) (node (lf 132507192107185) (lf 1062946278210371592) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 9463472261) (lf 9372058511608756486326) (lf 828752500919402510) (lf 9463472261)) (node (lf 130303739076749) (lf 107213926793232) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906183) (lf 1116992771199516688) (lf 128107668906183) (lf 128107668906183)) (node (lf 1876131) (lf 9298239987019668127816) (lf 1876131) (lf 1876131))) (node (node (lf 1140957189) (lf 3449251) (lf 107762206408726) (lf 1140957189)) (node (lf 12013838485) (lf 864785690750451747) (lf 12013838485) (lf 12013838485)) (node (lf 7449747527) (lf 9150449844055423057960) (lf 7449747527) (lf 7449747527)) (node (lf 66528037642313) (lf 138000521674774) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5972860937) (lf 3424567) (lf 127554489745446) (lf 5972860937)) (node (lf 417835) (lf 1144021519950659638) (lf 417835) (lf 417835)) (node (lf 16443482309) (lf 9298077842039919706156) (lf 16443482309) (lf 16443482309)) (node (lf 139104396091565) (lf 1130534364192292972) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 57727112241189) (lf 3375457) (lf 8560262135479863541828) (lf 57727112241189)) (node (lf 1663171) (lf 1144031966183538774) (lf 1663171) (lf 1663171)) (node (lf 1007709) (lf 7896107283534492270646) (lf 1007709) (lf 1007709)) (node (lf 7852679251) (lf 107761266884616) (lf 7852679251) (lf 7852679251)))) (node (node (node (lf 2617368583) (lf 136905641238713) (lf 7674737325460087685134) (lf 2617368583)) (node (lf 11142328850567594852366) (lf 112161125400592) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8560262138234951729288) (lf 1135017065582231568) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852630117) (lf 9372081008709192351820) (lf 7852630117) (lf 7852630117))) (node (node (lf 1171471) (lf 3408145) (lf 8707610890496253411364) (lf 1171471)) (node (lf 1098981675118133396) (lf 1008913530458210348) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 5436448785) (lf 8265105207707556298792) (lf 5436448785) (lf 5436448785)) (node (lf 132506789388457) (lf 1130538757541249062) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 122058542596238) (lf 3178821) (lf 1062958375522631750) (lf 122058542596238)) (node (lf 532541) (lf 1144019866924638272) (lf 532541) (lf 532541)) (node (lf 65426780905495) (lf 9372080991117006307372) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523751535) (lf 6124958618387998687240) (lf 8523751535) (lf 8523751535))) (node (node (lf 101716705222821) (lf 3342697) (lf 135253218738246) (lf 101716705222821)) (node (lf 8412634141899923931268) (lf 1144046255204073539) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1126021967398977738) (lf 9371909859828724056118) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 16712114419) (lf 8781713103371979554824) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 1140924423) (lf 2072701) (lf 101166882127892) (lf 1140924423)) (node (lf 8781505959783715651750) (lf 138549404860432) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928820162629) (lf 1144037459110920208) (lf 59928820162629) (lf 59928820162629)) (node (lf 9003074085041038983332) (lf 9372063014101892137072) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1225023080250851340) (lf 3522845) (lf 8781541981979301953572) (lf 1225023080250851340)) (node (lf 101717107859607) (lf 1008901984982138926) (lf 101717107859607) (lf 101717107859607)) (node (lf 62128917192721) (lf 7527055302971760164908) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040960235) (lf 138005085356148) (lf 16040960235) (lf 16040960235))) (node (node (lf 10773348921001831055364) (lf 3490121) (lf 15839133804) (lf 10773348921001831055364)) (node (lf 8523341879) (lf 1144024264971190339) (lf 8523341879) (lf 8523341879)) (node (lf 9076798002144061571270) (lf 7896107279136445759534) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372026984762366017710) (lf 828752500516749320) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1400875) (lf 3277173) (lf 134154915053656) (lf 1400875)) (node (lf 1646665) (lf 963862685005709328) (lf 1646665) (lf 1646665)) (node (lf 794719) (lf 9298059838636526469184) (lf 794719) (lf 794719)) (node (lf 69827109511223) (lf 7305649320498383061004) (lf 69827109511223) (lf 69827109511223)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 65428660084791) (lf 101166882062348) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 3342711) (lf 135255500439656) (lf 11745468587)) (node (lf 48933703852103) (lf 1144006672784883728) (lf 48933703852103) (lf 48933703852103)) (node (lf 15101321431) (lf 9298077853035035983936) (lf 15101321431) (lf 15101321431))) (node (node (lf 2751602697) (lf 1139548161054703804) (lf 1044936278552674324) (lf 2751602697)) (node (lf 97318524526761) (lf 139651063988240) (lf 97318524526761) (lf 97318524526761)) (node (lf 100344827939109294114947140) (lf 1144050653250650128) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7047274535) (lf 1130494775062216712) (lf 7047274535) (lf 7047274535))) (node (node (lf 3422724115) (lf 3309861) (lf 8560262117887677497380) (lf 3422724115)) (node (lf 135802505322663) (lf 1135002774548742190) (lf 135802505322663) (lf 135802505322663)) (node (lf 132506252353737) (lf 9297942734051098345516) (lf 132506252353737) (lf 132506252353737)) (node (lf 15772246187) (lf 1130522266879852612) (lf 15772246187) (lf 15772246187))) (node (node (lf 15369314469) (lf 3490125) (lf 1044942878038360132) (lf 15369314469)) (node (lf 17114341567) (lf 963882483530252364) (lf 17114341567) (lf 17114341567)) (node (lf 9076798001593970114710) (lf 7896125293534955274286) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1974385) (lf 828753600028393480) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1089541) (lf 140204310421687) (lf 114358605185036) (lf 1089541)) (node (lf 11068532865973856010252) (lf 3383707) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 99135164195684672269221896) (lf 1008901980485435408) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15101305041) (lf 8855355999663247949896) (lf 15101305041) (lf 15101305041))) (node (node (lf 9597722763) (lf 3162371) (lf 91269531746326) (lf 9597722763)) (node (lf 3691405331) (lf 1008913530189774888) (lf 3691405331) (lf 3691405331)) (node (lf 130306960629957) (lf 7379517376979811090472) (lf 130306960629957) (lf 130306960629957)) (node (lf 15503777959) (lf 1130511268005314572) (lf 15503777959) (lf 15503777959))) (node (node (lf 5838659591) (lf 3457325) (lf 1044936279760633894) (lf 5838659591)) (node (lf 16711688377) (lf 1080963977066709046) (lf 16711688377) (lf 16711688377)) (node (lf 14564352197) (lf 7527172396562072010796) (lf 14564352197) (lf 14564352197)) (node (lf 110016824868412175078228012) (lf 1130534362313244752) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 127005338443943) (lf 3473751) (lf 16376070260) (lf 127005338443943)) (node (lf 12953559225) (lf 1080981565829988387) (lf 12953559225) (lf 12953559225)) (node (lf 123709622509769) (lf 9372026949020989390894) (lf 123709622509769) (lf 123709622509769)) (node (lf 132507057856689) (lf 936849886690279432) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 11074117765) (lf 66528306077785) (lf 8781388847497343172622) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 100066497314832) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455598217) (lf 963875879145439248) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990891) (lf 8855401037858544992332) (lf 1990891) (lf 1990891))) (node (node (lf 5167489029) (lf 3211529) (lf 118757322850326) (lf 5167489029)) (node (lf 16443220153) (lf 900827139401121836) (lf 16443220153) (lf 16443220153)) (node (lf 7449665551) (lf 8265042157312772997160) (lf 7449665551) (lf 7449665551)) (node (lf 108807751488355205487820840) (lf 891802894427799588) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 153937533632520) (lf 3391803) (lf 127555698294888) (lf 153937533632520)) (node (lf 1548459) (lf 963875879145439267) (lf 1548459) (lf 1548459)) (node (lf 1098999269854691476) (lf 9298122878036193493036) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 139104127393965) (lf 16846274670) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1333122667058085896) (lf 3514795) (lf 129755526299716) (lf 1333122667058085896)) (node (lf 97926681079912863791333380) (lf 1144037461594194016) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12765696389844770111562) (lf 9371846809433940754486) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 16577880275) (lf 7969930263337716285448) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 9597689991) (lf 9187586568371679461560) (lf 8707836058382994440206) (lf 9597689991)) (node (lf 131403519221931) (lf 117653516083216) (lf 131403519221931) (lf 131403519221931)) (node (lf 7181279307) (lf 1117004865827602448) (lf 7181279307) (lf 7181279307)) (node (lf 6778560549) (lf 9298239994716249522262) (lf 6778560549) (lf 6778560549))) (node (node (lf 3154239495) (lf 3375385) (lf 1044931881579905060) (lf 3154239495)) (node (lf 65424633159703) (lf 1135014320024813612) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510223377) (lf 8855446054063609479208) (lf 6510223377) (lf 6510223377)) (node (lf 136905372803241) (lf 138003206242392) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 319523) (lf 3342661) (lf 1071971072335528016) (lf 319523)) (node (lf 1581245) (lf 963880277192015939) (lf 1581245) (lf 1581245)) (node (lf 103367511432038939215052822) (lf 8855256906177794457646) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523735143) (lf 792714907404632072) (lf 8523735143) (lf 8523735143))) (node (node (lf 128104447385737) (lf 3260781) (lf 127557308317776) (lf 128104447385737)) (node (lf 5839052807) (lf 1144050655733727352) (lf 5839052807) (lf 5839052807)) (node (lf 8389369933) (lf 9150666024534118629430) (lf 8389369933) (lf 8389369933)) (node (lf 16980582645) (lf 135249057988616) (lf 16980582645) (lf 16980582645))))) (node (node (node (node (lf 1335429) (lf 65427854778423) (lf 1044931879969292300) (lf 1335429)) (node (lf 15772016811) (lf 3506553) (lf 135256305746036) (lf 15772016811)) (node (lf 48933166964745) (lf 900814488306286608) (lf 48933166964745) (lf 48933166964745)) (node (lf 1827031) (lf 9298122889031309770816) (lf 1827031) (lf 1827031))) (node (node (lf 79791760605864921497911300) (lf 2089087) (lf 114359142055956) (lf 79791760605864921497911300)) (node (lf 132503030849705) (lf 878297596123529256) (lf 132503030849705) (lf 132503030849705)) (node (lf 100344827939107644646129676) (lf 7895981175048344272936) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7986798663) (lf 1130512367248523272) (lf 7986798663) (lf 7986798663))) (node (node (lf 12013723795) (lf 3227943) (lf 8707908128071660404772) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 864791194952532022) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 131956429430988) (lf 7527091331768779194412) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129722712141) (lf 1130538759554515012) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 8412490009117514285188) (lf 3457359) (lf 13289062470) (lf 8412490009117514285188)) (node (lf 1564847) (lf 1080976073842098252) (lf 1564847) (lf 1564847)) (node (lf 6510288983) (lf 9371864819434403758126) (lf 6510288983) (lf 6510288983)) (node (lf 62129722695761) (lf 91268592222216) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 4630585349) (lf 140204310192311) (lf 129751768203276) (lf 4630585349)) (node (lf 95119232770189) (lf 3506559) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455614661) (lf 1144009971319816208) (lf 114912455614661) (lf 114912455614661)) (node (lf 876611) (lf 8855401035659521736776) (lf 876611) (lf 876611))) (node (node (lf 13624270987) (lf 3227907) (lf 1107982275423682582) (lf 13624270987)) (node (lf 1466515) (lf 1135014319756378152) (lf 1466515) (lf 1466515)) (node (lf 8117504253868195217548) (lf 9297978760649094119464) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129454243881) (lf 1130493675953225742) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 12282159239) (lf 3506479) (lf 107763280150566) (lf 12282159239)) (node (lf 516157) (lf 1116992771199623222) (lf 516157) (lf 516157)) (node (lf 14161584277) (lf 9150485875051465343020) (lf 14161584277) (lf 14161584277)) (node (lf 139104127639757) (lf 1130531064315183192) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 6715398561535624495238) (lf 3359067) (lf 8560181070686570725444) (lf 6715398561535624495238)) (node (lf 1597507) (lf 1117010368419266646) (lf 1597507) (lf 1597507)) (node (lf 16711950553) (lf 7379562420672666271798) (lf 16711950553) (lf 16711950553)) (node (lf 1085498367919587504) (lf 1107986672530669576) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 13221798021) (lf 1693419988130267224) (lf 792724803412082702) (lf 13221798021)) (node (lf 61026049810471) (lf 105557613084688) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668971721) (lf 1135012667535654928) (lf 128107668971721) (lf 128107668971721)) (node (lf 1990819) (lf 8855446073854818779212) (lf 1990819) (lf 1990819))) (node (node (lf 112711552835717) (lf 3522827) (lf 130851950936086) (lf 112711552835717)) (node (lf 12684927125) (lf 918841537910636588) (lf 12684927125) (lf 12684927125)) (node (lf 12322920488879407054862) (lf 9371846801737359360040) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 132506789404873) (lf 138001058676774) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 156136825323532) (lf 3375425) (lf 936856486444400708) (lf 156136825323532)) (node (lf 2056383) (lf 1080969474624847936) (lf 2056383) (lf 2056383)) (node (lf 1761367) (lf 9298167914032467279916) (lf 1761367) (lf 1761367)) (node (lf 9298240007368015970476) (lf 7231754255613330292744) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 128104447402149) (lf 3260771) (lf 114362497499206) (lf 128104447402149)) (node (lf 125907840344261) (lf 1117024657037197379) (lf 125907840344261) (lf 125907840344261)) (node (lf 2056413) (lf 9150503894947532996662) (lf 2056413) (lf 2056413)) (node (lf 68727597867123) (lf 114358336749576) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 10134610055) (lf 1024123) (lf 135249460641806) (lf 10134610055)) (node (lf 131404458762415) (lf 131948911812624) (lf 131404458762415) (lf 131404458762415)) (node (lf 13758980235) (lf 1080981565829988368) (lf 13758980235) (lf 13758980235)) (node (lf 15638241445) (lf 9372081014206750490710) (lf 15638241445) (lf 15638241445))) (node (node (lf 95667109314694) (lf 3490073) (lf 12349374500) (lf 95667109314694)) (node (lf 11437512780695877238806) (lf 819750800632234030) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 44535388905489) (lf 9150666016837537234984) (lf 44535388905489) (lf 44535388905489)) (node (lf 9150666052579048063144) (lf 138005085290612) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1368227) (lf 3260743) (lf 1044953872617767000) (lf 1368227)) (node (lf 2072765) (lf 1080973874818842696) (lf 2072765) (lf 2072765)) (node (lf 119311441649815) (lf 7379562416274619760686) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507192090799) (lf 792716006916276232) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 128105521160329) (lf 3408241) (lf 135253889826896) (lf 128105521160329)) (node (lf 127007083520135) (lf 1144052852273938499) (lf 127007083520135) (lf 127007083520135)) (node (lf 15101305037) (lf 9372062982216054931510) (lf 15101305037) (lf 15101305037)) (node (lf 16980549861) (lf 7674485122781442850828) (lf 16980549861) (lf 16980549861))))) (node (node (node (node (lf 1335431) (lf 136905775538359) (lf 891813890684928012) (lf 1335431)) (node (lf 24741897609229) (lf 3375485) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120437257) (lf 1080958476085461008) (lf 44535120437257) (lf 44535120437257)) (node (lf 12986944728738600517712) (lf 9371954901322555981888) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 109960357789828) (lf 14093884496544902398014) (lf 127553281785876) (lf 109960357789828)) (node (lf 132504104607917) (lf 900827139132686376) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912724082829) (lf 9371720700947792756776) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577798375) (lf 1130533257969762312) (lf 16577798375) (lf 16577798375))) (node (node (lf 172051) (lf 3375401) (lf 101166882275366) (lf 172051)) (node (lf 9076653868811560468630) (lf 918834390481076278) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7718232147) (lf 9297978762848117375020) (lf 7718232147) (lf 7718232147)) (node (lf 62129722662989) (lf 1130522267014070342) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 56628540153895) (lf 3293521) (lf 1062968271664152664) (lf 56628540153895)) (node (lf 175926223028284) (lf 1135019267223158860) (lf 175926223028284) (lf 175926223028284)) (node (lf 66526963769417) (lf 9298122879135705120814) (lf 66526963769417) (lf 66526963769417)) (node (lf 1657386792527921232) (lf 936845488643768328) (lf 1657386792527921232) (lf 1657386792527921232)))) (node (node (node (lf 2483200005) (lf 9372063017957968232630) (lf 6051207674188580175886) (lf 2483200005)) (node (lf 103915728511117) (lf 92369915805712) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311039013063) (lf 963870381587218448) (lf 119311039013063) (lf 119311039013063)) (node (lf 1925349) (lf 9150593976835685220424) (lf 1925349) (lf 1925349))) (node (node (lf 1140957195) (lf 3326211) (lf 972878684648833046) (lf 1140957195)) (node (lf 12416606373) (lf 878297596391964716) (lf 12416606373) (lf 12416606373)) (node (lf 8707854109071898083468) (lf 7896071247040891846696) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129454227529) (lf 138001058529300) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1543675913) (lf 3326259) (lf 8707836071577133973542) (lf 1543675913)) (node (lf 516147) (lf 1135014320695902262) (lf 516147) (lf 516147)) (node (lf 16443449541) (lf 8265060173910305767468) (lf 16443449541) (lf 16443449541)) (node (lf 132507057823949) (lf 16846094424) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 8486322024707295297670) (lf 3490139) (lf 8707800059272789360708) (lf 8486322024707295297670)) (node (lf 680003) (lf 1144031961552699427) (lf 680003) (lf 680003)) (node (lf 778333) (lf 9150449851752004452406) (lf 778333) (lf 778333)) (node (lf 1085497268139327664) (lf 7969876220142187741192) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 2617319431) (lf 136905775456441) (lf 1044931880103510030) (lf 2617319431)) (node (lf 11142112669538808283150) (lf 109955995164688) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8560262142083443769540) (lf 1008916274136809488) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852597349) (lf 9372026965513663807564) (lf 7852597349) (lf 7852597349))) (node (node (lf 112161729912970) (lf 3211535) (lf 828753601907441700) (lf 112161729912970)) (node (lf 1098981675520901284) (lf 1008900880973791267) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 5436448841) (lf 9150503887250951602216) (lf 5436448841) (lf 5436448841)) (node (lf 128108608430249) (lf 1130533259983028262) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1237135) (lf 3506497) (lf 936857585956028486) (lf 1237135)) (node (lf 1126004373065187498) (lf 1135012670153392192) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 65426781003847) (lf 9372026947921477763116) (lf 65426781003847) (lf 65426781003847)) (node (lf 62129856929839) (lf 8559919828922833928200) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 101716168335497) (lf 3211625) (lf 129755660517446) (lf 101716168335497)) (node (lf 15369609413) (lf 1135039055815114819) (lf 15369609413) (lf 15369609413)) (node (lf 1728715) (lf 8855401025763917086774) (lf 1728715) (lf 1728715)) (node (lf 1675407238955417700) (lf 8707908112678497615880) (lf 1675407238955417700) (lf 1675407238955417700)))) (node (node (node (lf 13355901063) (lf 2089211) (lf 7305649324896429572116) (lf 13355901063)) (node (lf 131403384971407) (lf 136350381572112) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388921925) (lf 1080987063388209168) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443547845) (lf 9298276029010826690656) (lf 16443547845) (lf 16443547845))) (node (node (lf 44531361882121) (lf 3440925) (lf 7969885242734605287460) (lf 44531361882121)) (node (lf 105015777091751) (lf 918829986596020270) (lf 105015777091751) (lf 105015777091751)) (node (lf 62128917192777) (lf 9372080988917983051816) (lf 62128917192777) (lf 62128917192777)) (node (lf 9150666052578913616040) (lf 138002669437008) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10773096719422698307588) (lf 3408201) (lf 1071984266475061352) (lf 10773096719422698307588)) (node (lf 4362592303) (lf 1135017065582231619) (lf 4362592303) (lf 4362592303)) (node (lf 135804653068487) (lf 9150449847353957941294) (lf 135804653068487) (lf 135804653068487)) (node (lf 140203773485231) (lf 9076473698983914684424) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 8560118005452542083208) (lf 3178869) (lf 9003074076237361938520) (lf 8560118005452542083208)) (node (lf 1035937878814244998) (lf 819747494782369808) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16980353229) (lf 8265042170506912530496) (lf 16980353229) (lf 16980353229)) (node (lf 2023543) (lf 7674521151578461880332) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1597579) (lf 136905775440087) (lf 7674737324360576057356) (lf 1597579)) (node (lf 11068316684945203691532) (lf 3473789) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57730333810761) (lf 819750793317302288) (lf 57730333810761) (lf 57730333810761)) (node (lf 1585320401323098192) (lf 9298276011418640646208) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1006739467) (lf 1148555360443678910) (lf 9076536757075279380502) (lf 1006739467)) (node (lf 1080969475564880044) (lf 963862685005930536) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 121510062301381) (lf 8264925063722461151272) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911047) (lf 16845438984) (lf 16040911047) (lf 16040911047))) (node (node (lf 1237015) (lf 3244331) (lf 11812519974) (lf 1237015)) (node (lf 106115288719529) (lf 963870386754863158) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990867) (lf 8855301941074556616748) (lf 1990867) (lf 1990867)) (node (lf 68726792429645) (lf 16845946950) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 88859811084653856798556166) (lf 3342675) (lf 15570763880) (lf 88859811084653856798556166)) (node (lf 21475369022) (lf 1144026466477916236) (lf 21475369022) (lf 21475369022)) (node (lf 12691900407449987498056) (lf 9298167915131978907694) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 132507192074449) (lf 1107982274484158472) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 10000343173) (lf 2039929) (lf 7231862345302922264590) (lf 10000343173)) (node (lf 6936768500368374268044) (lf 95668450738192) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119310502125705) (lf 1135007169977434128) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925351) (lf 9372026963314640552008) (lf 1925351) (lf 1925351))) (node (node (lf 3020038157) (lf 3482023) (lf 108861718052886) (lf 3020038157)) (node (lf 16443138213) (lf 864785697394393132) (lf 16443138213) (lf 16443138213)) (node (lf 5436399631) (lf 9298023796645367906344) (lf 5436399631) (lf 5436399631)) (node (lf 66528037642281) (lf 1130533258909286422) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 153933104447496) (lf 3473719) (lf 107764488994884) (lf 153933104447496)) (node (lf 1007667) (lf 900825483422752832) (lf 1007667) (lf 1007667)) (node (lf 14832672917) (lf 9371864818334892130348) (lf 14832672917) (lf 14832672917)) (node (lf 132507057627309) (lf 1130537662727225452) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 57727112241161) (lf 3408225) (lf 8707836088069808390212) (lf 57727112241161)) (node (lf 1728707) (lf 1080987066810892384) (lf 1728707) (lf 1728707)) (node (lf 778323) (lf 8265042165009354391606) (lf 778323) (lf 778323)) (node (lf 7852679219) (lf 7674737322161552801800) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 4764852231) (lf 136904835801273) (lf 108861181181966) (lf 4764852231)) (node (lf 11142328850567594819598) (lf 112155286855696) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8560262142083443769480) (lf 1144024264971190288) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315693637) (lf 8855446079352376918102) (lf 7315693637) (lf 7315693637))) (node (node (lf 25839664226315) (lf 3440913) (lf 91270471270436) (lf 25839664226315)) (node (lf 1098981675520786580) (lf 1080958476085461027) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 6510223433) (lf 8855401018067335692328) (lf 6510223433) (lf 6510223433)) (node (lf 136904835899593) (lf 16845684774) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1843393) (lf 3195205) (lf 13288996934) (lf 1843393)) (node (lf 8389140541) (lf 1144021520621748288) (lf 8389140541) (lf 8389140541)) (node (lf 103367511432038939215151174) (lf 7379517380278345973806) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826572574767) (lf 792711608869699592) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 97318121808009) (lf 3359083) (lf 8560262142076933308496) (lf 97318121808009)) (node (lf 1630279) (lf 1144046259834699888) (lf 1630279) (lf 1630279)) (node (lf 1810525) (lf 8855446061760190873654) (lf 1810525) (lf 1810525)) (node (lf 16980549875) (lf 9003074032256896827400) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 4899020807) (lf 14020088513050675216444) (lf 972874286468104212) (lf 4899020807)) (node (lf 8781442908838841073806) (lf 138546787147792) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535388872717) (lf 1117024657037197328) (lf 44535388872717) (lf 44535388872717)) (node (lf 1892455) (lf 9372081028500401651824) (lf 1892455) (lf 1892455))) (node (node (lf 1225023080250851336) (lf 3178789) (lf 9002902910864219226148) (lf 1225023080250851336)) (node (lf 135802102669479) (lf 1008913530592428078) (lf 135802102669479) (lf 135802102669479)) (node (lf 101553901350691461164236816) (lf 7895990184446622285868) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 15906726091) (lf 138005219573878) (lf 15906726091) (lf 15906726091))) (node (node (lf 10773348923200854310916) (lf 3539273) (lf 15973351534) (lf 10773348923200854310916)) (node (lf 8523341871) (lf 1144024269602144328) (lf 8523341871) (lf 8523341871)) (node (lf 8191327264458147414166) (lf 8855337970971087274030) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1080995317913796782) (lf 7969732104954111623176) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3154485291) (lf 3309941) (lf 135254426697816) (lf 3154485291)) (node (lf 44535120453701) (lf 1008898681950502928) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523620447) (lf 9371846814931498893376) (lf 8523620447) (lf 8523620447)) (node (lf 66528440279127) (lf 7969732107153134878732) (lf 66528440279127) (lf 66528440279127)))))))
set_option maxRecDepth 524288 in
private def p41630 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a3c2a883e8a72b07a404d53938f76204211bc23704560d5a9c8d29f12d54e3e41b88390d3a4c1a9c6c9bb12254e2e2e984aca713191c3c253878d964e1699689d4a7070ec433183c88b0b20d43bb86508b07160c2e88584a57701e495d53818a3a16029bfc7c30cee19429bec04526994dd61739374a6f71a3c2ae83e8919326ec464431580d20262189c31306960c5242dc66b10b61bca9bcc66b10ba1bca9bac16726e9243e074890f11b3280c46c53778ade0fe29bac68700c206829b9c7c310a620e21f9c3bb07e54dc60f7845501354dbe03983f685bf061408e82db85be0d1416d529d80f24a729b6c56d07e54dae222866d0dd91d4e01e8095002603523a7c7530c6e1d3a9b4c5010bde12da9b3c86f0bce030c9878723044a287c493c9f3124d4d9634286caa6c707fc12e53618a5e17729afc0a701a14d7617d82f506ad4d6e1c4830ca4870974438924282f725344ee403382ca00cc10e817a907704a48694837906e190441d5359a2ca459c3c49162a6af05bc0dbc6a5036d12461c1849092970d044ad894aa6ab28ac49eca0d12794d4e43b8356a6a30904124820901a54d3e41a8833061615fa9a6c0a701a54d2e28f87ca93f325ac50a89f8a69305c41048024a68f005c3285345876601941f44905920a27f64f589fca6870ab41ab534182de1a84328533f942a231a99ec78313a9265e4dd8996a677108c2048e8ea673081c13d523b90de48ea99bc65110f21f1c2ee53358d2a1bba999c1172663001c47f8a13114d4cbe0b2929302fd28661bb83989177286445d89bf0c31282e50e884b117b22f450543c787620f1a996ca1312d14cae0b2817aa65301a404b53278d2a1bb2992c3b10cb210541e353238cb2106436553218fe6222298fc4650bc2122206dc6110726228a06bc0d70016036a98ed30b0c314c6e2f983cd095d4c6643b860d105e228298bc6e50a061eda98ac38710ee204c45052db86ee4b6a989c7ef0fbe1942988c8710ff6224a987c3630e462202986c61b26170e74984c9c5138e255a445c877070e1824450869d06d617c444586fd25f54c1e30493028923081c14482808917122c2dd8490a60b179c38c923aa60721dc1c388a2a60317dc44552ff89ca4bf63ae91eca5f721d4444888b0f8619c4328409d85221eba04dc09d0012026a456c069013522ae00388ad11554be6381847287f701dc1fd52f790ee204c45085d10f954bd630d889925e748dc4de52f1938223ae50688ea87f70eec2bd86a307f54bbe1c888a4a5db05bc17e81d903694bae32d817aa5d30e3444f52e78f461e0229ec7ab08721bd2296c52d0a7a1772972c16f0d3607540d952e3856a0d5a970c5f309654b7e3f68866a5bb0ab418752db86be0e7296cca1313a94b5e0868134a5ab0d6c91548a590ee22921fac3bb07e94b4e28e85dc916b22d44ff52d18aea1772967c90113ad4b3633d804f07b94b2e4dd8964a48b1eac9224901942a24021fac56f086e0fd2964c43912131a6496248b991722422134c26904c60d5a963c3bb07e94b161dd83f6a5770eec95d52c383060092960c5eb0bca353a920c6750e99263e920898ea57f1bf43bd52bd90ee06dc35086a511494aee35383f6a5731a940da52b782de06da95ac207050e0a02959c5f30a894ac635192af87760fea956d2990c354aae1dd86a707f54aa60b786a7036d4a9e2f78501095d4a963858792a54714742a548d1940623424c5ca271315279650189e4a54321d4445529f942a257a94ec6a70369268651389a0a53723d44df48bf917e263a492ca1b12494a6691c89be9353271c4d45297917a269294ac28d07594a4e4b289bb120d4a461b4926e935b257c50a89ac913f21dc44f528f92be28544eb528d86f20dfc6b7522d8c6648b44f0528b8dfa1d2a512ca250f25125624a85dca513081c13e46f78d2e1bb237ac6f50c6a1bda943c6410c8e1dea942c6350c6e1dea941d22114414a0605a870b24dd49fe34e8834a4fb1e54512ca25144e27b293dc11d07b2153293cd2530e36287c3c989f1917e27c2929c36124a549de91b8a16a4eb21c4302875d112549ce1a88284a4e305c40b98356a4df081c122522b90e21d74915526d88de1772935c6bf0f29491e4379246a4d3254447aca1b11e9499e925839891c7255c07e88c19182238a932c36d040e0a1c0c09263094a0902931c18106da08fa930c35f06b634c292fc3bd077e177292ec0cf0312091a92dc2b7249d49664f78796a4af04543e68546a4ab1c6c11252538bd61c6c4405251855a493e103836d06ad49362f58150a49748e44a852338b6e48ca924c37706ea357a923c5eb10fd49160f582a0939723fc3c1ca1312151e063c0863f0f0525661cc88c391862562498c8c3126122a645489cb0c65490e91f8898a48327cc516523f945a24b64f9892c9253289c494523d8a3a151a91dc793110227be4f792399436286291bca27144948d605a8244a46716ec267523186da0902917c63313aa48b650989caa4570de4302889924530e74913ca25144e253a912c37724470d741ce80bf12ae054c910c8c111f5487e05f8153243b03f490dc8f51436237290cd2191a76030460c5219817e0324633521789ca0e862fe861a873f0e84197839ea42b17941ae8150a4271d843ca461f88da12b230ec61f0b6e1872908c375073d) (q (ReplayFast.packedGroup 6 0x4d3e4ea86c4a1fb130c25f90fc9d8f01b49634a2780da289a25dc4df14d1094e308815c849b11bc059414b9166244a0a4c4bf0976130487c8ec71ffa43c483b90d9013e0ec4987816700ba257445388d50212041c074814b0292093412993a0a64f229c4ae531fa51e4c7a990c9d7253e4fea4cbc99713b54c7e32c86c8a6234e349cc530f88fe4c92982c47f07894bae33983dca57b4a1c419527ba50a4c9a93cc4bf097a411a92ac26d24a71a840d9521f8d4e0fe2513c69907f1161634e858494371a949a741b583a206d2509c86f260928364379278940b0d8490f4a0386c64d9a4f9c16f257927ae1b1925493bf0ee4a1749d3807a503a4e8c40d27e5273e1dc937e939b01949bd49c782ca4baa4e2c86f261d26ee43a93209117222c98349b98c064c424dbc4d9263d26d62f9927a910721bc441417982ca05e20bfc16502fd05de0b2817682fb05940be43c387620f0a1e2c3b107890f2e1d883ca8347059c0d1419d82ce06721f4c3b307d1067e0b3819e912b21c444a489b90e2226a44bc871112d224e438889292b721bc929487f90de21fa440c86f110122664388898879310641e448b192b622c24a1c95b128523f64ad88fc91e3256c47848e592b623924a4c9c71291261e4e389c492fb271c4c3494d938e25f2477c9c711dd247e4a6891e916f253445b4935937624d2459c9bb116525c64dd897091a726ec469498593e626124bdc9f312f5246e4f9891a91c327cc4704979941a25e248cca0d1231251e50d89469243286c49049839436260a37dca270df526665138998814b289c0524939944e24e2499c9eb1265233e4f588ce936327ac50248cd940623324caca03132924de5098936914f284c45346fb93be1bea319c9d30c6526be4e88632933f273c319499d939a18ca2e3c9b90b8d266e4da85c6933326bc2e34949936e171a4a3c9b10b8d146e4cf851a926f266428d4935933a146a499c99b0a350d064a483409243251c1a042ab926a0aaa48fc9370555233e49982aa840b248410248cd923e0812052c8cd014922c646780a4800f22c400348af915e001a453c8a7000d22ce4598006916f22dc00354378c8e1d2aa1ac69f07e550ce03493caa73301949cc536f87764dba9a5c879269500ce3308032a5f30ef497c530190ea4c021fac07707e91f2e43c87ca842705c4109489d90ee2272450c8771141228e43b88a2836705bc0d941b182de06c2239c3bd08e5063e0b6818e835f05bc0d7470990f61c22444c8751111221e43a8886910b21d444243f987760fe2446c8751119491e1b2924687bb0ee41ee430b80ea0c2a9f3c6a327cd4bb603a92eca77b01c49de5319871a4c6206dc87701b54aa603c92a8a59b0ee4966543180be019481d542f89460f72a16c351069a0c3a95cc0250c8606ca94ec51d0af922b60f488ac8493075c94e41a18d0e059c95c81a083a701ac0b781d304d606ca121c243068e0922a15c435258950a63c486c4a743171c1a093a1136d509e02184350131509603692c4879300e41e4542380da508634f92c4a83f1a0c95c9374a8231bf43a452d980d65042485c68512164b649b253bb8ce64eeaa0ec2a1249e0a8aa0dc0690129506615082a324a30e24928541783d225b247dc8fb06824e864e3894892d301ac0eb93a6922b253448a490b82ce0ecc485896903424e841f4541588de12caa09c2f306ad50460e98094a81f07a404a540d80ce025aa05c0952813002c07754078086112c18a5405826a003404a54038d3a1bf432852b9a67a1b2a185c16f06164ae2a00c16f05fe1a940d841b582de06d40d982f304d14e9e0b793a6a6db1a8c9b643c9876219641e453ffa4d20e5a4d9c3b313654d8635282ff26e514fe29f9360a7fb059c12a819ea7f70ec41e453f982ce06829fbc26d036d4fd6078808e836f01d40b7830b036d4fce32b884726c94a760b7929ca7e317b431549b38aa60fa24d2c55f0b8e269450689b2a53b0bf494e53ef80e64aba9d3c6a5274d4fb637f85dc919701e4955417b919605ec36453eb82f6232a9dcc57727714fa648a8633129a274a9bbc07726ed14ae29585dca7cf0eec03b857b07f14bd62f98546942b17fc97a49e3942a278a46aca1311a94f961fe8096a7c700fc04c53e18086025a4a2ca27128a0d029efc3ab05454ea634c93a8a7bb099c1ab53db86da0b729ecc1b901354f5e323877ea7ab00fc04b43f787761a6422083f6a7a705bc94e4a079022281c48a454d90460c4a2a4c5490b9615329e8c8230b054f3e0f7809a92db00fc04a48d991b225b29e6c6370efd4f2e01e8094a79300f404b53ad889a4eb29e3c30102694eee1dc804927754f161d5822b27870cb41c593c1858a0ae41ab53bf8df21c929bbc699077610f49bb53bd84d64b929bdc3b305ce4dec9cc938da71a25c29ddc4ab07b912a6254849b0bb94ea633693a8a77315cc2ee53b78ae204d29dac24b01dd4ece02280d2860f204c3284305860a0c1c1ab53b188661bc2503c94d140d25960b781b4916b22d44b253af8d3210cc9d6c66d0de54eae05380ee84570114054822b01a14ea621986eca74f0bfc0da53a58dfa1dfa9d1c7990d2a1dfa9d0c54f273f0b8409a52bf8f324afa99fc20f06ad257e99f895ea73b00bc9c1539b82ce1a4417381a0a733059c34981a0a5db1a6c97653978766) (ReplayFast.packedGroup 6 0x2122a72d2371131538e2908112a9c306ec88e4a1191862842a6fc75d113153763fd8896a9b71afc3cb54d986ca17ac3858880a9af060416b54d58a3a15faa69c7cd05b153460c982eaa99f1ff46de54cd86960b62a65c465099d532608a82daa98f13d4509493f925a24faa62c73d2541530e51089870c2928965128898a2171a7488554c1925a0962a5fc6a307e552f64c784c8a977181423294b2a9731dac44c53d7a7ae1322a5bc7fd101a3992a5ac1290acd52ce44c898f099d52c616e94af86a20902a56c51d0a8552ae1a68240a95302d40aa54a78c0a525aa52c1150a894f5e4c7889aa71f4e3c34e93d6a41b1ff490654a3917a28aaa50c949145d14a629485dca93f04a4a4ec3e10acd526e4068896a93304a4176549786fa52563fe8896a927523c2445491a50a1a54378493192622642a41d483027d523e4c288f8a91b26a4517548b8d4650924bec97d1441522623985dca90f287ca42c9850919520e47a88e8a90308fc1058748a8ff069413d547d80ee4b1aa3dc66f28f301040c74a278882289a9d8c66d276151de349819ea08301c4820547587262282a39c609114151c60399420a8df19ec22189dea07f01c481f546d8c824f5aa35c047031d244e48983fd1192023aa34c667208d43ee33d804f21f5519e0d9925112c9519603a82fd12c9518e05592f8a8c325441cd545f8e0a084a9fac02900aa4fd20bdc17b011d517624985dca8b744449fd54598c52515e1d58160a89710bc4ef50ff8cda11144efc04913bd266e4c2899a839f073c87f539f8cda4e7aa24c04501a1511e03b8908a883199c1e353ab8d324eaaa1cc7ab088a1bc2a18c46d0e11505e34c86f0a78b0ab418853b590be113c37a53ab88724dba0dac2c3036a18d40c782b7045209a41ab82f7035d4e7e21983dca64f1a9c0d9531f84520d5a987d409012d4c162a786290b694af61e3928f0d914aae31a92c4a4f3010404c525386da49ba88ac66f031d44464b388b902f9440e020941aa203199c995929327f543fe34d866f21f725940d99251031d43e61a68244a1ef4cc40bb50f388a2026a875c7ab0de1436633d818ea13b08cc0c743f780da0fda83cc06d121141de480817ca09b010404a504b8876025a824c2712755411e01d93fa896f1a1c0df819e896312c42e684b6a0871e0c821939900364e7a821c69300ca1e0c9da819ea08309e435092b6a07f09e492949b3a63e4c3a29ac38b062114ae29a852a878b018c4d94103a09a441425f83c5220a12fc0814fff87020eb27f4c619128e26fa0ebc2ad05a9040ea20944702063fa40eb806b28823ffc04a503d8b1e31c27f4cfe921d540de1078650a06b15544084fff80864aac22b4ffd8c7e1d227f4c10300d64aaa764c7050152084a757c69d257925be3f685428207040c87448d58d2a19a43cc86ee8d8b19a43774103a09a040c88284bf078b510422091028207040c25f91048207437c8829441078a5124362810311aa43e421f910691ab235402e883f12de10fc764909d21d60eaca1c8eaf20ee4f147fe80f3282d3abe34383b100ba059c0828039264e3ff487d932512ba1e0c45380e5034525be87b806d20f1040ea19810301e63ffc21f8ffc8d8b4414881806d0d89052603680948207040c86c843f21b5040e46a83c100d225bc21f90f91ffa00d49938103029204d487583010a76440442090fe92df41e487b48d591aa10fca2548d5a1ee10d487946c58986444495788450d461a7c88a43c5a89251041fe91050d8a1154220844d11aa3abc81d9043208240fca188693078a40dc2a983e912d625bc94f89b1027240d481e90471fd24f14825885d2091411e01a9304878b1a4c034943328363fa4006802708fe04d417083c512ba1e0c0d1824b24f21a543d0877f274a0a8414e87050752091a46ad4410d8a11048829047220a12fc46a54558f424cd2a29c2390ea543c6335869710a21bba46ad4410d8a110422a944911aa00f49e5801321d60eac06990f102c143f6305862aa1e3182c2f7862a91ab51043628441089a43c4a2483fd220a3ff423f8035013e03cc02e83c512ba258487e88d511a21e8407480cb28a3092c10a829ca88b0e341ab543985c20b9c19688592201505e04f930f006a11fc4ae896111aa234407480cb0496085414d50fb88ea11f43a9823921f54c9e1d8805d02ce4c9a362c6c52099442e943883ca08f12fc86c46c58d8a50e488250018be222124e9c6730e911b1686f9441086a01b41fe91052002411481f86870cb240f44e98fe9261e4a7c4eb86c50f1a411c87ac69f255d4006a20806d087e4414877900120f3130c957869f2215400688290f500da505c03689d3076201740b384c322224abc34f9079200200e41e4809f288943d6a208435220a01b487a544f933223caa0fc659283d51362f68544a897112c8785449a1d207a48775447887e440a888c4c3255e1a7c888544592ba045c45350f589864abc34f90f4a64f027c01a9326a727046c089530f806a4c3a825c83f10ae412c1739392a887057c6fd5441a09a026c8748ec7220a07a425f90eaa87f0d0c18b543d808650ee33683dca87312fc881542f855a0b5a9f9c69710ae1bca9d0c1ed01354e46021806d012d4e3605580d2a64f4c9c987537fa7220fa29bdc54526cf175c2574995932a25824eec8b713b9))) (q (ReplayFast.packedGroup 6 0x596e06d87552c955966b1f965791ea5942501c35f2a3e280c511833912b159561c58356aca7047c0a2565192a20e7ab27c38f05094276023909cac9b253c494964b81c60972b24c36d03020a54afe82dcac8f58b492356458bae12b2a98c7192a61590e0c381faa95f0a54a575641838605d416d82d7022a0a940a382eb0b121fdc433563f8bd6556ab1ec3cd0a9158ee2d8886aac73256c2f592832ab558de3288817035a0c3ab1ac71b234158ce1a88246ac630af4123562fa4a20a82b16ca232c57230c1cf56298486091c10382a09043021c0a24817902e20843284535855a14d2b13c18103f558961b6828b0316081c12056238ede1dcc32854e786fa539a0dac1cd036928564388a14ac3b17dcb0e42f188060bc2ac8c35f2b2156561b09594936710544d9550386fe540aa14c681285157be32b95eeac4319940be557789b255da921c605248555ae2fb956aab4b19b4ad254d786da535aa1cc66d2871440601d910090e700e49fd46fb90e61bea49ac3b7126924de1db893692670edc499451b876e146a155c16b0555247e0b5891e919f05ac467420582d20812466c1691199069e14381a6ac3f0d84acb549b86fa526aaffc36f2bfd57ee1b295faa88300eca2055c183aa5702a3bc06528ed4ec634c93b0a73b106c9ce536d87764db286cc04f21b1550e1b59542a8f7079ca3d543d889a50f290fc079243d500e1c3930328062282b0ec87528b9069e1c88779034e4a22b0dc5e109e2186aacbc5e92b2d534e1b285eb11ea48e40a894d3248d4d6e0d2935aa937180ca4d5619895a12c42eb80b50a9604540a656178c060de43fd9545073d5856304838d1141584e2f785050c5558461ad8396abeb17a4afa560f8bfe1862b06c7ed0a8d582e2fd85e50c3158263ba80daac0f03c409e814cac0b163c30e56038c3258069798896a8ff0e24a3f54758c2251d2affc7e7110d57f61a8834503020902a57c36d06520604a5794d6abf717ac0a955f9818237caafbc747260157d60608152860f206418353218726184406d88a10ee20c1a129c39304a5129e24c84a70bb90bc6342802f0cb20bc49b28595066f4dfc9fd42f1805e4c82177c2f1066e0bba25bc057096d57ce94f9468a8531954a145079889a41e2af8c69710aa1bca96bc06925ad415e7af9057037e413aaf7c68310821b2aaf6c009258957ae1e68460abd312843a455e58cce5792888c66700764442af2c03b2bc944468889382abcf1cfc069534780324d1aaf2c3c725264caaaf1c749019e1d2aaf0c04701a156d621795b4abbf10bcaef52ada55a2202aefc4a1259908f6023823cabbb012cae755db809e573aaecc9fd0fa9575e4178316ab831e9c34d95c0847b19d411e818eabab1a5c9d655d38f4e19a4a0b55d18d3a1dfaae7c2352a65573633787ab03c21bc29dac7ab03d64ed2ae5c03d01a5572616582c90a8d571e2f5836511014c9e03c9326ab8b17ac44055c391fa288c44055c18cd21bc2adfc81b0af956b63398043088e56b29d1c6fd274556f662980c9181d56ee0648c08ab7301641f455b78dfa4d02adac6732b5956ce34188450d9556c60c4823eab5f19cc22195ad89420f72ad5ca89017e28daad4c63f0ea1569e45c8632ab4b112442f86f2ab474cbc1e355a1981e0304693559f8f3e1432acec69b0365566e21a843303e928f60608a3cab33226c1728258937717d41b789baa1f71a9c03c90faab2f03240a9472b8e561cdc328559589b217840648153291e55daac9c6730ce2150aac8c5e329f5563e307882302661602ac6c39b2b1724f44a9558990f6561e38185dcab0b04743f68548ab0704b40988024ab0317fc43885e5128d55fe28e8586aafb14742d18544aaf70834140557987720ef425655778bc25472abac7350e521942ab9c5ff292a4bcc30c5571810e0402921c1ff01c6490aab7c46108b21a64957556d917e269a921c37f0ed6490aab5c73b096955a62f2955aa92b0df4a4a55678bca556c94d8618aacb139c2fe95638bca556cab0d29b0c35557e30e80fd2abb23944e442278bae174c2c04223844e0ccc1115555851e5552aadc361017e054aaacc5110961555e8da8fc9080a472aaaac1a504fd443e37f8472a1bb3e0488781bf21b9554e1c894c390360a0e30688a084ff0a0c1a6827e938b1784a6189c4aaa31cec256554f834a0c4aaa6c7752a91546626d9518aa971824aa4c3911145551e1cc9545a44e225aaa1c5f12541550635281b0aa7f07fc501553d818640baa9dc36b254154e603881aeaa6f1afc8bc55358c1a4c0aa99c675031d24c612e8931099d534e08a94d2aa63179c440552f8ff654b65059246aa5701d40d75529903a2282a93c87110de3912a92c75f1129548e494825ca92b17fca4a552183fe0892a8fc5e713895476232848caa371f9c444551986f21d74a8bc605144954560d5935aaa2722cc4d755118e721cb4328550f86f2537630194dcaa1b0de444b550b8dfa19c43a454df8c0a537aa84d48d0ac553161b894c4aa0f0f042a1550583020b52a81c75f1131540615682d8a9ff174c25954fda4ce21faa7dc39929f3492c44054f78bae12caa7ac5f1111153ce4be8486a6ab0bb49aa8896a9e3119424354ef8d7e2132a62c5f1298953b633b83dca9d71a840d854e98eea0e4413e80710501539e3fe88972946) (q (ReplayFast.packedGroup 6 0x5f0e1b692d92eef0624bbb57c1912e534c514540b80ce502abdfc1931f0d5ef62ca919aaf770ab440e830eaf731d54451576180d204d270ac29302c127d6bd38e152ec20e8c4fa57a5ae9a5194b5a825293eb5e9410397a71c2a5d8419283ab19d6021c4fa97b786da3e8403595b1ab6202524fad7a5040e5e9c70a9761064a0c9c73b83ab19d6021c5e28bc3251209ec3aa876f01ba39cc35f84e911cb03fc3ca88e513e95e96bd38e152ec20c9418c83ab19d6021cbd257b587060eb2bd9c69b04f95ec6034806702b950160349404aec35e9c70a97b12ec156c69e595b08edf58943b787732f66588abb0c38519d62f145e1836d075a0a2414b8d9f1ce6021cbb082ad2e3e5ed473c875f2f6e39dcb8e881706220c3c097812b24aa3f8c7a3896d2e2d5ede35f919f234a1a543be57b586da0ab4b8f8bc5178621dca3a965d06ae59d473b82292dc219ac35f919eaec35cf4bb08fb0af6721e4b6757b1af4e3854149836d2f5f0e141d657ad8026034abd5c3fd0d95516e01d945aaf53047c090815d01ba5d0c12e8633040222dabd2d73d2f495e9e1ca8160aeb70e44bad57a59f425a6488f57a381365e72bd0c6032a055e7e08f8252af3b021c7d0579b871e493ab12c7392c495e6608f815caf031dacbc0579790465e560998310af270d7cbc8c379073a253cbc7d23729715e362f3848111014d3e402880b11524d3abc5c009035d5e2604d8fb0ac83064cb2052a9aa824aa40d780750b055e1e0c9812905dd3e0e7c181bd1fb55e1604480e32f07138c07f578181c6097abbfc0871f615db6156971d24a221e4bb6577da49a491cbbdc1152d955de6094880d05dd5dde01f82d4920b24143ea49f38c220e4c4f9573dae7a378abbac35105b95dce1af887eaee340540789058aedf4ffc0a655258ffa5492127c24f11295db61569251071221ecb1b576b817e5dac10f81750fda0b6abb5c923128a0a943f682d8aed31a7441e576786da58cc16a576581e23ec2bb1c181052a090abb0d69922595d7e3028896aebb1de4977575b8ef21ddcb67564b9252036c3aa964aaeb31fac0c382da9cc3036ca3a87551036398407184e90c0203f446d88dd131623d426785bb02a552be3f694aea643036c3b69320aeaf19d416e57558fee2292ba9d25f25f55d4606d94750c22497c2c2574f82ea0b5aba6c3910ef209f43529680ae970e44308925f0ca25b7c3bc8284ae934ffcafa5041816a091a4f9c9f320825a02ba3c3930c2253ac4f99680ae8b030490e574384061d5c12e57418e764c02b9fc35d2be9592e6cf8d4f03fe592ab9ecceb0326367ab9dc7550fee5a02a5cc60529715ce635581c6ae6f33a4a538caca9d30e3c14582070eea53a4b4093a725115cd6b1c8e74ae671bac4355731ac72377ab97c955072d5cb62e585d709695cae0ba82daae5305ccb6a572799ce54c46695725816a5c8e44092832bf55c8691c88f50bd657ec44080b50e16494aa7fc5c929fd5c7e43d820b06ad5c761b6818b0fd60b5ab64d6c901fd5c6eb1c8d00ae331fdca3a571786da0d5c16a818926915c56b1f8d00ae0324e449481932e015c4e36181c8ae230a944a2424f867a093c175570f855e493ab86c5eb06ca5c1c0a856df81da5b7ab85d51f12fa59ca25cd43302b90296071837b03fe0d8c43785eb017e2814b1f88f311f224a44a288e1124e095c12e82a7055203e4112821f0d1a06643b284b90e4200b40529512ae1301c40775707a506491ab82c92711f15c0e06e8252ae03534419e82569b9757d46e556ffabea3622b7ecd9129323592808c72301864042b7dc18b048d5be60778252aa4707fca91963eadef1b6cb56c18b2d595bd686c82d4ade717ccb4756f1879a12c2b77c2db21b21522b39c5e70e4659cab76c7090ca127ce0db89f300e2094a9e6c6352799410682089f300ea0572b75c12902855ba60fe8356ac771fb4b1d56e79ce258e46a656e5879e5a6ab71c351068e40dab70c351068e0b5ab6fc0eb00491f2e15887caadbb0b5c16c804b031d5b6e1ba839cadb32b6456e865091df23bc4ab56d7977e2f0432856d5855e0092b69c7770ef20e4443b96ceada31fac43156cf86da493c93882b10ca15b362f983cd2c8a150aa91d52311e5570e1b185eb2b8658fab65c7cd05b959d64169674ad9323044ab56c7808e0b72b62c27d2d6a0a02a5ac80129695b0e236846f04255b061068284ad7f01242305037a4e240dc1ab56bd808e4452b5dc0e31ac95ae6039845cad6f01c49d356b580e22592b59c39f12aa2384b58c08701fd5abe1588356ad5b0f4c3fa867cad5718e431a8838ad5358cc16e56a786ae49c41058650ad4b57d466956a381c62bfab50d41b04a54c7e1b682b7263d5a7e00d8134ad3b064c88f569b88c2115c03692aead3301ac0d75697a8360254b4ac06704a55a4e0799014a4b7081c1b6925b047d5a4619e8258ad1f0f34256568d815a084ab45d4752ba2036ab44c69d04161dfab43c18904855a161b682412d070adc1ab56818c222272b3fc7d513fa267ab3ed63f1a9559ee3bc8650acf30adc1235677ac5a2202b3ac8270ca159ce061967189ba5472b37c51f0a8559b61059430ac7b16c4b1e566b86ea499ab34d247022a1f342a456678c224bbab32c8f52be9598e4d8899eacc30cf4b25565f8eee50c2b2ec81d28e9) (ReplayFast.packedGroup 6 0x21cbdb4de18dfa5a126e5c0871f4d36d66da8cec9aeb081c43b974d24a2519cb5a807504a52e962018fbe8edf01c4144836d0ede0c941d6476f80e2081c144827b01da4a244fa8bc9064e0c646ba8dcb174a53a43b74ba5a5125e745d28cec9b975e746dad737145236461b297209aeb0db4ad84cb9855a0c325e4c07105125f625d2c877040e0db4553975b2e4e062c3a282408edf2f245e3876e8103021c7d74071af4e2e94bed8081154235d465c83290636384c6da89f31c2e1ff46c88dcb00e2057430780e32fb9372e9ab91829b2306dc8c14cb9954235d4a008cb905fa3d9470b97d12d012a861928327063221ce0d780752a725004b4c819113e605743078873193e35946ce8da10ffa021c7f34873a47e33b46f28e63010e04a47b7483b811216740a240df81c6037a040c08102c10f56034969482ef0d94bbe4081afb62e944fa808102ed037e7d0806720b1020618c8327064a020404380df1f420b8e03396bb20b1037e040808701be3e84092cd9d00d2019c0ae82530c1e36846c888370ffa20ea06fc08703260b8c03380e3209d02060298009193e32b41ea88731b963e840408089198e0dec5528aa106da08546f082cd024a055c06f4de1a1d217ac1b2836d042a0b7408a8151220223f48aa8a23079a220438593509bab02d4be24dcb993e21cc1b683d505925f8c483cfa1210204dc8584873995a33a4034806702ba094c3078ced106e038c3fe906e87ab17ac1b2836d06a20adcb924177afb62e944fa8319064e0c94bf3817721520f546f080871f4217ac1b2836d12da026c9e5809505ba090c02187cd0e16220c50e8a21117a48846e5873f0be6377cabe86bf1baa165442743d5842a021c4398d9d07aa021c7d085eb06ca0db44b693cb05ba090c3e6870b1106287451088bd24425bfc926873f1b361afc427813921610f56043836d023e520c08a82dd0f9a3e842f5836501364f2c04a83d5048600343858135110614742d18a2125664884b7f487383260b8c86a896d0136025483d83fd004e010c88c866702fe241c9658872a1535f9c1b697e8a133021cb5d906c9edb08fc05a82410e1633761b285eb2e450b8e0c98f8482ef5f9c1b68c9f19d232b40bb97e92d4a538c005811d05ba1f34b7c8ced0ffa0b8ca96813b11f704e47b642e38ffa41d47bc813d2a5904962f58365154a2a844378ef306ae07f484c81250252048466e860f02ba0374854813720f6054417188faa15341b47bd80b721ed42667b7909920e2022409e90ad220214dc85454e386da5fa4553836d1de6538c1ab811b26915a962f5836506da25b404d93cb012a0b7412180430f9a1c2c4418a2124425a942f9957d19ba5fae09490b082ef32b41b6821502ae5fa4bf58ef306ae0824bf68027023a05da999d7072bf54cc63cf845882ef047c5528aa1266201f406fd05921d2420406f933302ed4cc67bd94831f0a3d7c0bb81170332037c99857ef9446220abf6caa3154e0094ac1810d19ba0b7440085950f9a54b2bf5c5eb06ca0db4a0d943312da026c006804304860b7409a870b0f9a220c2d1851d14424acc91096a4afd317ac1b283512e4b0904b92823eafcf0db40c482b705920254bf1979d29c72a9c779835729c64d22bf1c1572fc55f961188356afc73bcc1ab822f2fc35dc47d057df942e48dca4d57dd906e41babedc161174a5f661b683acafaf3d7c7f580f720a55f4e7af8f4d01e63e5ab92c70b2e495f2e99a86ef2f871a5c452574786a208fa7b2c191247d32e6a9c969929d632e46ba80872e8e3d9470b5457810e3e0e7c18f8e9c2b0c640b04ba5a8ae2e92476c8e111d92e96be582ad174a3854be997c32efd5f56352807103655f4e64f8191247e33b4a3a80db06165f4681f8252a47f0dfc91f57cb974a3854b4c81912e8e5dfc64f8cad19da0dec91f57c989f61e52be0c6ef266a1a5c44f57778d2e20d2baac4530de95c5e3aa9754a0db57ec90d80f8974b058414b8e1513ea41b4156830f061a047c097812b02665ddc5d2977f06da0ab4b8f8215154e2a8c64f8cdd19d21654b9394d308ea28a447497bb19da21dcb3a83572e2e062c9a4811505ae01340a0853b23820224af2910caf770dfca6e4ba5855a0c34bbb830f0fee0db4b8f97bb2e3a5f24be08817174a2bfabe0d271010e3a7a5d2cbc9174a0dfc30197c0af932a9c5518816925f03fc460892ea0db058470a906d193e021c14b8d9b1f62026cbe497d11b395f266b28fb12f925f4c85d8067025205743078d90af9301a4be5941aa9070d94a41924cae4f0d94b5292832e4d41b68368e152f925dfc65657cf857a0d5abe6c4fb01fd5f268368e152f9e3ec40448cc72f9a42ec0ab97c8af9b04a409d8cdd2f8f168c8cd506daf8e385404d8161052e5f3c6ef97d11bc241b4bbb806928360abc09a80430b565612836c09b052e377cbe88de12f9a37943af906d00ce5f4a836d6bb20d95f4e04d896d2fa541b63c0906cafa742ec84481390b62466abe8c6bf233e114c2749194af9f064c89657cd86da21dc308947504a649c40338095279625b400881892ece0b6c33887c328055f1e70a97c6af9725b43f6818905b55f1ebe397c981c6416abe3c09b07fa085403380950312010c877910123115dde1b680692eee025291fd781247e52e2be2d2212bf53d963b580e31ec9)))) (q (q (ReplayFast.packedGroup 6 0x454514924d20f623f46a88a2310ee0e1c57ec6112a6222041ab8d370e165b0c2f9853f096a02a4068424f8f4e0d9c07e8071049e353ca92836103fe245c15289232e4a353c0ff837b128a21c4b258e7892470d844798923029a362410f491786c20b5c16c8175022a2bf2127c7a706ce03f44378365049e02fc0ff963f11e623e4493821f02ea0b5c15282ad128a3794b5d8299122d093e1b287a706ce03f40388d4d049e0ab416c8115249a23dc4758aff1aa25aec98c82991a8232442ca8d9b810e051a57fc365022a49344798895a46e16f61bf94b8849f01c46a687870f4e0d9c07e8d13049e3544b5d82990385093e1bd807115ae2b6c2f5836510de1ff42de924d1c26045416c82a5049e285c92388810fa21f3ca5c8a291456248449e820305d61c940cd922c849f0dec91b8939049e25122dec37b2f1e23ca0fbc7a706ce03f403885bd03ee0ab416b82d902ea045444a8d4f2a4a0d846cd489587020d9492688f311f248dc493965d112a02fc0ff821e912b352c6a8837f0ebe5e8444a8aff1a8107de3d385bd06ce03f40fb8361017e07fc4f58de306f636744388e791cc239ca6cec0bf06c25dac08a814d11e623e44a28927054a5d3c10f49eb83fe02fc1b0886f2c7e23cc47c8927043e27ac0ba8ddf05ae0decb8841f780e21e9c2de80fd1a9e07dc6a5491d8b4a48f20fbc38506ca01c46898367075a070c48e94c301b651d44f98d410eaa1fdc0948d9d05b6045492688f711d6367c0a0807b011207dc3758d2a9b3f16242c997331a55367603894c31a820784435858901c613a491988db01fe02242d88d2a923b01c4689837b06ca35443af891d0562367416d8115249a23cc47c923713e25e8444a8d410fee219443185ab0d565f246954d9d83be078443588630b621694695883d01121a747f1491d85ae534c0f08a2910c61fdc44a45bd8f4e0d9c07e8071070a0eb414c85bd055a597416b82d92dba05d408a86d910c61fdc411891d06c202fc6cdc1ff15fb5ad40a6491d80e2353c6a88d4106ca49341bf860311e648dc3b5889a8b7b0d9c3d38385075a0a6407e8071122e353ca92973d1bc633ac1b081ff06f6021c48e955b029a16f408a976a923b0dec47988f911ee24e448d88eb2e72590248bc86f06ca070c05f81ff2c7e23cc47c8927043e05d416b82a5128a0dec84c8cac838701c46488d13010e0dec0c9891d054a070c49c82eb0fee51d457e8d5083870d944798917249a070c6c4c1152e552bf61bd89292f0124761b282d705b205d408a81c3249a488448e47a780e2367cb8a88f311f248dc47087a71b362bf46ce4aff8fee5e5257ec38500e2340405f8367075a0a6464f80872ae241b457e8da1294e40647d88d65007a50cc96c8cb895fb0374a3a825307f612fc8c747a780e2366c6cf80712e2a23dc47588f9124e238447989391a0202fc1b18aff15fa0d9c07e8d89054a0d2c1a882b1055a0eb414c8c9f010e55c483684d501ba1e9c08a82db02ea087ca748339298651d43fb96fc8f4f051ca418589023e21ac0ae86d90ba61e9aa74cd9f2e2a23e448d94e903921c2c35587ad10d6218c34e883d0ae256c6307815c9b1301c41b380fd05ae0b640ba8d9f2e2a23e449388e11a020d8c1c283ad0532362410f8c9f21b257740fe957106ae13542e785db095948ce300898b1342133c2e285629b37367cb8d8d9a81fb03f40b04bc5a496491a07ec7f32b622f1407e80bf2e4639cc07196ff131613a43b0923314095df62f984acaeb713ec0805725855a378ab91d5b1178a5d4c07ec0710f9a353c56d8ad72582352c1b280e309d21d843f68d4d248e284c91d8a1f144234dc38a870d11c227c491080fd01fe1e5492680bd016e01f4044813d0d5a045408b88b71a5654b431985f3079a1fe4b9256a38d7a1e5a5e2c367070a5c8c43b92710c2256c4b5d930305321d543b687a30ee21e74a3a89cf0f8601c4bad96a3178a5df2b51c0bf06c207fca3a963f11e623e44948927043e5a8c836825d04b60dec0dd8cad154e1fd4b3a56a3a8ea1f0cb51977d8fea1942badcd4f1922038c043906d016a03042588d36aea71f34b7657318c1e04cc0ae5723ab625c8c3e696ed248639e2b93c6a310695c8e0388d4f2e463542b92d57d1a815c8e1bf87cd248e5e3c50b4de586f60dfc6f257218d4a20d2b83d221145d5bfe46d84e901f95bb6b83963ead770e1c1d656b5ae0a087aad8c7cd00e256c2b52d7311a255a5647e97eeab63367cb839714aa4b02fc6a747a78f4e1e8436696ec9b13367c68094e90e463622a74cd9f1a025c5405f94e391f2249c11154e18c22497aa59c6952f8552ae3528862a8cf081c1438240a1cf486c08050d5a79600f4bd64f7b9ef6439ca708f9a9ef73dec0df81c121a94d5e30294b293b327944ec523f90ea51d406d86110d3a5d4a88cc087038543de14983252f5d42a6a5583aca0f70deca92506f9f42447c0dd90e89f0b0db415b97e49ef73dec0de8f84a09f0e0c14483ac9f5f190c324877a80e326ec0384f778d361bba7b2c013035d385e060814e9c270d94afa4db58ebe4692466c365249901c60b0838500e122be46688ae9aeb20340948f7697931834aa449f586165a02038c07102c11dbe7d89195233e114c04d407180e20a243b78bc9064a35d418c832713ea36d41928289040e) (q (ReplayFast.packedGroup 6 0x9d61fe9440814b49a4b08407182c201c418880a5098209d418c828d13d6549480c8d011f611986321869d2d820092188c161014a13041c482ad04ea01c41b3831905220a3499f951515ae344c3308add2dce0c44b1a80a509820e2415694e9017e1f347818916862302941c482ad00e20c446a04add814a01c456e9639014a0ab41c4933f17822efc6769637017e0b6448b896d1d3d2b761568389267e2b7456c8cad2c6e0b644b68fb09a2721dc9ee80da95af5c8c56b44c189820582648c101098603e248cc3eb08bd1dbe3e694c8898309d4052807106ce0eac148828d1a2613045e18d4f1bc633ac4f58e771ce61afca92836109d255c446e88df11ea2464aad814d0392177c2db811502ea0b6c16a87cd0fea1f841a994e72ea239e2260cd13014a09d41468291075601c4260876f2c7232b23b7c0712c72353464886bf09d21dba260c0711a96377c7388ced2cfa02fc47988f920da48dc47080dd020212fc26094971cea51d412983fb202e34047d24d13814a09d41468291075601c46898d4f2a4a33ac739836109d255c446e88f51aca556c0a6961f0e161fb42ef81151ca20b6c86c96190a9216c42884d6586c223d4492814d04461fb46c44d1384ea0294146829100e2344c656963919d9344e13a83ab014a0a4414683831a261fb42748fb1232a026c228845310d5354647095709a2701c46a58ddf1a2602fc08f812920da397c06e95b09a2701c4b3e88f7290623ac08a81450fda1624b774ced810e339a330d7351aa109d68a58e1504ea05821d3c3790c0a0e6c9139496866f0d7c91542b98c8e18fc41c4275a2960e8c19280a504ea0d4415c82bb056e0cdcbd2827b02ae03b40389181210243a488f90b1006e05943328061020a241c6808095202a010c6b2915508ea0ec41e5895d016e229a19bd14b064a01c419b952513d640546808fa0866f452c192832700e2344c67680872e6509d68a58f9f28ea02941d183a710ee0d5c308930304ee094c1fd869d04ea49c4b04933f064a01c419b96c72ee23e841ea941b12da010416e433780e20b2c166972326e6273c2a78571223e41648af90e9210245f48aa917300ba1a4c01b866108020cda7cfd14b074e0c9419383a3014a01c4b928de32a4a33ac4f58e771cf21ff47cf96c720293e7e1658f9f1e9a404c7fd89690f86400c41a81bd0d2e403a7cfd4991a0200247cf93a70f865ddc7bd5725a2960e9c1928327074602940388d132e4a5cacb63d499008a5b1ab99cfa11a025cae05f9014ae4b01c4ba98d12acab168c28e8d2b879a4aca689cd131aa2353465687fd1f42460c6958d01013620dc3e69655202954560979514ae4719c43a5571b831a0b6ab8ac6a5107152ae36694aaae2348a444c5707810e35d2b7fc17102de09f2b7ec60d114945268a490e1043a401ab74c2d51972063ab5ac6750e955abe3aa8892ad4b203444d5637855a1fac3ee9636a67f21ec99f55178eba13a4a8b56559aca592e28e85a32c8317cc1e68542a97318fc3a554a5825e04ac01252c187060d9c1d64d4180e20ab46a794d311d22b6456e80a5195a34ac3e682d905ae0454025811b028e5b7c2ca97311a8134ae9608d4f297234ac6b243118fee1fec18881331a8134ae1b285f3248e54b451085890b2a16749108d411a56054428e83cd2949569e2f9891c99db33b4b9b97072c7d55ee3718510aa5321e4b575513808a011c16d54e9adda39caa5cd3331a9d5236a468280a9334d7c0688013041a55eca46c27b28d71a844b252d386de546a805c5f325a5359605f80c11a6d02b6056945e9a034f2c01e801301a132b60438c90993f5f4cbeb80f101ea402a052c9bb01491cbe2fb93010e5e48fa552c0dd2f312a8608f970290e7138c7e742e387aa025a092c39f129e48dca5340fd91ea556a052c0fd00e205841c28325064e0c641d58873024a2a84b9e80a5195a02fc04390151f420b8c9e540a582ce064c55280a4824b359464f80bf010e40547d0812527952a8607e83851542447a439c3851a02344c64888732d394b664009498a13352342af45258a4a1772780c6eb012d398647581429bcb0e2cbcb4da1997251ac16a4d9f8f9a5d3a6cec38d2a5132e616a867905b12bfe1c5830e95fb01dc09a491f928a247c3194adb855a595256bc2d70cea5b724f5c08719d507ee0f981fb00d64ada491d6c306ad03f64dd80fc922f5ba448b47a7ae0a0892127c675251507de0998cb883870de41ce40fd82c203f403883670f4e070c6a7952506c207fc48b8923054a0ab46f1837b1e0225120e1c7a703ee093c1b380fd038602fc0ff89eb055a245a0e1c5eb06ca07dc12787a706ce03f40388d4b03860ab41c082d705b2012c08a8aff249a354447e887714462bf20e1c07103ee35341278d4b15ae2b6c2f583650f4e03f4b528d9d054a0ac46cf89f303864934afd8119022e02dc6f28a1711021c346d04de586f621bc4a282031b43469c89687d10f9e06620e1c9f306960a94038837b1a962b5c56d836510de0d9c47988fd125224e44a28a230406491c3e887cf1b420af40388ad715b6070c89690ef0372066cad381788333066c0cc95129b4318441bd80db28ea44b484487550fee066c0cc81192f520bb26cfcd4d1a9635443af87fd234a49fc8d44d9d8bd60d941b380fd00e20b5c16c94d30096) (ReplayFast.packedGroup 6 0x62462cd861c941f0dacba049a99352283ac47c3953021623634c83f2b1174c240e158898bf6163430c585186fe580a70bc5e91c2d0bc602c82f0acbf0d74c2847e386e21f8a107c20f2cbd588601b962092170194485504380de410a956c5e32559621e1ae9878a9cb17fca728618b10b15bcc375835877605bcc1a5883b0765114c40cfb7082a3f42c3fc59b0b1e3512c3ec36310fd61ee1b08152b0a30d84c2852b982de4ae2c3cd3ff02a561de29c977cb0eb14dc16c5873a506547a91ad4d32bf60d4491a58719c263572c37c07707f161b6009800901a161ae3538650b0d316642c78c54a26707040dd913284230844384467d8fd6062c33e583db0763edcc1e8fd0b0cf175c2e68546ac03580430d54e5a9ca26f2c32c5ff2a19618e2ff83792619618630e985fa6120e7ac1fc16d307d617622d83b9079e1942c2dcf7b1f1661667748e89037e3b32c2bc379142961569668548b0a70d4415696c4b0a30d94691584f801a0abc08d96e8b09b1664c2653938a424e4ac26c59b18b560de0468144b06702240a2581d85626072c13d84d304e60ccc1b584d98b6317cab98c32b09710748d958498e7a2b5ac23c5e51409605e067981709616116a6989beb08733d42cb8cceb0830d740a9583bb07646f420291d0b07f05c4120583d88063f02c1dc411083a46b2c1cc35f038560de63584eb18bd60d6353872ab06713acc18d573186960be335866f05ad609ec138c5ab05b1ff44068e0cb0570de4a685817809e605ab01c5ff2c0560a666d8cd72ae632a2b41c16d2d05609e2758c66b04b0f740078650a7270abc9c958238c7a192c3a854798cea51e2ad4c6352b516086165854aa07b4b3481e47d98fb2034ac0fc7f505ad60763f0934aa07b151416985428a67166c81e45298a6614a2b53c36d2d4d606e702961f1a415a0e0b781f0a96323d4b0f5445a392477c2088fc6a26b0db4a58510786960d0c16e50db80da49e27c5c2c32d053e1e43b82ad28893df68cf8f7d037a07047c34f7d9efa06fc86b4f7fa20e3dfc0de81c11f153dfe7bf81bf21b5441e8838fd1037644d2c0cc59b0b32332ac0bc36d00920134b54581586a20d1c16e5813a22e3e440df9146aeeb19bc3359351048609040229774b023184c0b0580f86b60d7c572580d8bc6178470356d5a4e25b541ab54fd8326448aa68c35f29f94396806821d21c942b61bd94d0a0ff42b47cc813720fd602e2cd884ca0fb45147c8813d20f960261ad835f1835601e2cc808909f2109ab64d6c9073d5a7e009969e9b131f6c6c456a389da5a8ac02c0a52c3d600e1bc922929b91cbe1c9872ea9c7032438e94e32c3d5486064871d2a4160060ff8258af431c740648222ab8b0d9447a92392bf6571405a97a0a4ef540c93b953085e70d5c179827aafff02d425a57fd8cd219c443157fb86460694a16947eaeb30ca4bac57f98f1e45b2bfbc3932cba530c09a57f5807a4d32b3ec00b2cf95f0633797c08fc71d0c3f188868e5f21dc938872eafaf181407197d6ad23064cb4894d0a947528c4264d519aa223e2bf9c3792c6d5fc60df911ea1cf030487395f4afdf06f47e456a586fa5a92bf6c60f27015f9e1b5974f87025d3abf2c36b2e795f8e82c8255223d5f761cf894f2fb748dc6a057d185665f42becc15705094cde3519336afaf1dacb9c57d38c6a19d40fd57d186464d6abe4c70b08c61d6abe2c1ed229557de1b895f6af875b6cac582eeaf6f02bc3ad57ad8a2245b23adc5f3096a5eb425946ad8eb61ab43ca57a9872621dc93897a925415ed600d801501dd27a648a89e8af5b0f3428857a98e6248fabd2c5f30bba126c2a557a18e16090ab75c5952dd539c61b28e70af3f0e1cb775799850e06941c49288ae230de4b884f019e0207c2bcbcfcf211e04dc861579580360034069578f8dd616c4af556a58c065a92b1bc35d2e9149369269247022a58dabb5c36524515d964ec8724aea705b40b781f2aea309141058784a5cb4b94434574f86420eb2b9ec5f52a355ce623284dd099d5cde3e68886aa771cf4a9d573586d25cce14996c682970ecc0a5573189d21322471c8e3073d55ae1dc83bd15ba55aa3a0c5f70e815c962879026ae0b1f0c41a56718bd259c2b78c383051a5bbe19583acadcf0dac44447418e821f8c44256c787020c7c1d656c18d321942b4ac761099d59f600480eeab2f0e2cb985521aa425c14acb567b8e1654ee2fa953a829701940a59476ac6b58d4a3f56378f9a2472b1ac35126b5398673088f6aa4b09c414f54e986ea5842056c27701590506044814084c7098ca16425f8382451a12dc25f0672096aa73c70b0961532628196f0a93334ac2eb931aa7bb5e7c176528187ae19f280bc8d304091fa63f487db1a253e7e3f4886a9cf31e8406d4e7792a25b6a72fc3650bd623d491c8e5e9ceb1c2ca6d4e719c264a0ca984e5fabf64a044404e5186fa537a70ac2912f69378e1af8bc5978a0e5a6efc1fd128936263f486509acb17ac1b296952bf5353e00e800f01a535361df83b90a851f66023804505a91f4e3fb82ec8c5b1f6431687d29a830de4a6f4d138eee59ea676d2372a1932b616c804b05ad2f0680c8bbfaeca416a56ec01f0022034256bc36f0fe6221a038c9bb00e127ae1ec811d2565245e2ce842c898317cc25a85d70a950c46b74804105a9))) (q (ReplayFast.packedGroup 6 0x2852669c73f0f65258e1b1871b2559231e1b785f12a3523161c388a090ab199c997417f806e19940bf430986da493cb8f877e857b0af41848fc48aef15dca5f45098a1221548e9840b23c521562078421239d14267ea8fcf080e3f120f0c1e1239e46c420991d2861346c420d91d2857b0af47ea840523810af6200840f1f7907860f091c107fe478a0f0c3df080e14220eacceb10ae1a5c42a919b03c2075415e8fb120f2463c203919521d6452a15ec3fd081e463c9f382bc83ab215c0f081d51f621134be2809a83ab215442b919b057a078442b81d5231e10cc9f341d590ae0754184912c83ab215c18581d522950c260f088570d2e0c2446388c512021e0c4b1901921fe465425f84bd20b6469403790492295258e42b914b03c2215c34b8963037250e4aa2919492c751dc125815720b612fc2639195234a11149d195cd234200cc8774309aa8a46548a5830929591bae11990d8861343fca1c901903724fd20f0c8572296215c42a919b28a63ec40f082bd827642ea0f0c857057a46548c48855233621448d394531f624e744b388b919d607841fd845883c31a5c9f3918f03c21bc43d084bd2349078601786630372078418442bd90ae462442a919b10a2469ca298fb1273a259c45c802f0cc633ac34b87ab057a1bc4ae681b9061305f487742bd90ae462442a919b10a2469ca298fb1273a25749968cd319d620fc21c86eb231e0af49a2912d02760c2c85d42bd9f6201643d5939d12c627f44ae87830cc63c0c34b854f0aa642ec185912d0d26514487795a30096063c16782bd04521f541ab87b906120e4c41e55a39f62561609e9088a8a306ec8809451033d514e669885110ae21548cd9189234e33ac34b914b28a64654875c45321d5514ea29854f144e463c2a990bb144e463caa2c4bf295b055c82d545383da198ca56918f28a60f0c4ae932d268a44b4185806b217625b409c9088a8a711d423e847f2342514c80c54ad88824e829a2c6932689334e42b918910aa466c34b83fd19a543ae0f690ea8a1346ec20091ce82ab215442b919b02aa19b442b850899d733ac0aa53ff807605fa0aac85110ae19bc33681550ca620fc8d3918921de00ec31688b527f505560aa866d0cd219bc32988572312468487787190e3600ecad15215a7fe4852739ce731046207471a4e739b7a206c6e34dcb86f2180caa298388b1739cc44b415599d61b7c36c81551bf22154336958510a2215c33786690dbe1b6437095ff0b16466c8c4835f05b60454a568dcb2db649a44664dcb9b9637044118e2ea95b100420d918f1f6201b404c4dcb9b9652b440e85931b8152b62c98e3e9b971fdc6e54e739452389e47a88cc9b970de4301954699d7215442b866d0dbe462434b919b19a7100420d8fb1284a463a2c5c6e10cda1b6436f885710a2215471e8cf1011a162c04d8fa88b1716642c98e7319d6399a0aac85510ae05548cd45138bda150a0aac8570dbe19b4370815510a219a4289858b3136317404397888a27334c0aa866d0db21b7c42b885110aa52b48cd85130a1238bc2c7815f30d1144e28e85430bda17ccc3485131c4e372c2cc91e29b97372c62c58a38bae17342a1589d8ba218aa713ce2718b213ac6324e2789f213cc713586980e231daa56c6e10dbe026a669c66910ae468442a869710ae18dc36c98a310a21b7c33786690cda1b840aa8cd3295958062ff96009b6b17cc2a14cd38136334c284809b0e365dfc6074cd38136162c66998a71b6a13f428891949b6b6274c344cd3a1520a24669877f2efe30846da8c5eb14f01c462b58a3a95a0554370866d0dbe215cc51809b0b161c64bbf8c52a65f4cbc1e558a580e2318ac51c66910ae4682c4fc82327a552b642b8855233505560af8154a1530da48544cd386d20e1c98383ad05121dfa2c5c09b0a133ec420d918882ab1aac42a885110ae1b7c33786d90cd219b4370850919a6627c8cd91a10e36628c2c583692152178c1449559016a17cc2a48543022a17442eb851d2efa1354a5685fb0c360d9494d8154a95b32741b2815511f227c43ca87550ebe4c0c672458b9916162c2f994ad191d628e0388bfeb143026c7ea589f90aa214442b86df0db219a433686e10a12334c6648ce72336162cc4e8cde99a7627cc508cc919ce1664c508cc919a6339c27598a2b1436284669ccc319a6166466a8cc319a613dcc51c51323c5627ec4f8cc91986628638c91a0b13f026cc4f8bfb01123f542c98ceb19a1627ec4f91c131461c64276850d236d627ec4f841b0826628438c98a38b2617b42a1851d19bd628604d850d1f95627e04d8fd5313e0224600589f8e3213b428691e08a132144334989b0dc219b436c86df10ae2154666989f0a126284602809b01123ea2c50d89b0b26338c675c5ed29591426c4d8ccd19d61664c4d8cd9199a33c428484ed2321627e37086df10a219a4c4d8ccd0db233c4336885502be33ac27b989f0be615242a181150bae147425a8ce3016a17ec2f2814f2536185a9c5c5ef271618aac4fc58b19c662762f994acb1370dac443523d8bda168491e589986da0604b54567986da0d44b3c58978bd6185494c9246a9cf26fc47a92392bf6571c05a94e6a7db564c3a4887b27d94c2e1af930b2c1d282e5059772a9f30d7c38d94f92c216256272875d242e624e3c989f11385) (q (ReplayFast.packedGroup 6 0x62b433d800306aa176c1a4834f06a605b496689fb30ee14dc16c8eb1316a1aecc35869f0f621e3cc2d8cc89d633a1c2ed870b09aa4b34c3b89fb1d623ad409b8ebc9d633a1c26a89fb02ae3b8c25f8eb09da309c4a8d4149808205224ecd42913b21ae2767c87b10ee1a7cc594ec1849612da4f3c2cb13cd3afe95d98aa9d734e0c9478eee9d4b3ae41648efa9d3b01ac04a4e8f80ce3a3a74dc2c91d493a6699687830766059c9cc9345100e20344548cf70e22336a663cce9199616bc6634ce98b6216b46744035806a61a2747c041315a0252746c87910ee1a9417f88349d0f3c0c16585cf0bb23a16164854a9d0706fc76f4b3d9e76279e4208f488c5f1d843b58e3e80070ff44f38003259a3a1a001c9e700062cf4742862f315a0b2416989e700060ff4a2985390d2e3a342518e8310ca1bd2746ce991d1e3c542108f169d0b18bc33783fd315a3a1437a86f30d2a3a0c11e96bd04663a3487f87b29d333a6474884071d253a66205840f1e413a364f38e8780062cf2741d8ad0bb6173c74190d9095e1e9425a4e858c5e0d242e783530bb21fb42a3885f05b13a0e1aa85db0692173c39f84b30f560912317ce8313ce000c1a483531e123a5478c840f08163cbc791862f0a6e14e4a2c82d89d07000c4f38e831d0a3a1c747840d0c523a4a743c411084a18a478b4e858006279c741834906a63a1c747840d08063a4c7428e8c9d0f000c4f38e8306920d4c20e8411084a3c1478b8e858c5e14dc29c816107560b62741d33b1d22104478a49fb8d6e4b324f3c3fd315a026a317d8ad28de43620a5c1670295000e1fe862f000662b486d46bbb16a3ba235bd8ad0bb6173caed86eb096518be31798b6800b27dc4fd88a911a20014065462f9d060ff421184250c5e15b431886c1037e1adc95d8ed08d6f0eec1ef98ad10f6176c2ea85cf02da436433d9453259a0854c3593370d3e11d47698ecf1dba3b6416593bf1db6279c3dd95d88adb15b435b88411dfa0b2c7a446b78baa0eec0b685cf10f6176c33d93371e9515b641f887910ee3c1c35b856d1e1d1ade4208ef505963c32318c3bb07be62b443d85db0baa173c0b68f1321b219eca2992cd042a61ac99b867f0d3e11d431886b71e4e3ccc7a285371e861eec3ea89f70f064dd41fa8ec08d6f514c33f867b315a1adc36397890f0e57a4aed8f408d6f4b3423a98ad21b208544eb89d513c61e0c35b86b98df21e2439246b7b15a1adc79295db1dc91ade2ea83bb02da173c43d85db0cf64cdcaef920b1e624dd41fa8ebe8c633b4c76c86f90f125d94bc4462f9d060f7c7898f1d059614dc77c40039d0662d41fe98ad1d2a3a3486c92cd00061aec32a86570d6e1ae474b8e9b0e7e1fb467740039d063a34a29869f1d3217541dd816d0b9e21ec2ed867b266e3a741fe92cd08ea62b486c8215316a3a54955862f0c62000c748841f0f1a3a4c29b8e9b10821f544fd89e50e4a49e2001d2ab0c623a0c74694530d3e3a642ea83bb02da173c43d85db0cf64cdc74e986b1d0e0ff433f98ad21b262d474a8355069221dcaef89df1d0a09144f089e713c65ad43c189fd13ae000c36187d527d1000e00193f90d8e1ff455952ab82da3a0c746867b30d63a1c0b394530d3e3a642ea83bb0b9e21ec2ed93371d3a19fc1fe98b51d2a4aac74895df1d0a3a5c4f286f9133a1eec9f4ce9b05963a2a955c16728a619fcc56841f1d2614dc74d88410f761f544fb88a90df249e674b95db1d113a16a29869f1d324b3423a98ad21b2085433d98b51d2a0d541a495df13be091474b96b5277d3a0e1dd887b06aa176c43c85d5069e173c43b835302da0ec4c5b8659083a4aacc3593370ca219fc34f927900a601dc039806d07e23a1418b82851d063a1c74e8e9905ce09540b38d631ada068c3b1880327d149e6c5b841d07fa3a7cc569278a55762dc20a8419083a0ff4c5692ab21b63a42955c6790cea18d432c83b1069e0d4c9b792ab00a601dc03c806d1d0a3a1c7498e971d363a0c34398ab1d321be412a98b91d3a62bc18697c4b173059c3dd82e70c6624540d158b79e7662d60b6866f295962ae43d88770d3e62acc59c7a30ef55f1643c88770d465f12c35c87b10f20eecc3558758a7261d2af4c87b10ea3bacaf48ee4b16321e443b86a5106562be43c887710b215b2b93c87910ee5c9a2b6c6a30ada20ca777c84726453bb6a298eed0cae3bba776cee508463bb4364546f809e0d541a4946e9e3b195432b8f3f1e52577c78e58ad9e06077477958ab90f60d541a788770d3e51c413d8784a8df51bcad78244b15321e443b8833106a153c1709310ad831fec7a55311a6224d12a56c87b10f20eecb604ea1805200ac7504efd908252b429b8efcb14f36143ae8d7eb0d312141e34ed39daa3b4476995df1dad5ad643d88750f0e1e2474b82352d695f162b6883caf1319543c486c6ab9b1d747a34f2f9e5e10447494b3d9e3e2cc678984051d3d2c8e59e8b230ff62cc2ad1c9fd122155162b7947caa3721ec43b869f0f0952b64228ef89ddb1e34771869f1dd9514e43d887902da0ee433d86509e133c6478484051d29078e0f1809aa8a3141406b87a3202950e633b923ca7eb0c9c70a539d89e21c649565367a6ce32043918c64a6cf1c7438d8c68a65f1a1c365530b8be64d9c2a551a586f2178c98550798ebe) (ReplayFast.packedGroup 6 0xebe5c785eb0741028e2cd8bd0806b2e3c2f580351dda186c2fc8efa806b28cc7738b8f16d617ac43783af077226f44df89c11316268447a923911d622f446695fb248e571c01c80350cc63bd4771895d12c22e542c485a313ca23443e78b87022e17ec77e87ff0196027c05184cb099e266435c855710993bf646681172bf628cc1d780b7114e01f409381449df70eec1df861d0c3616242fd85ff170e56fc5d14ef98b82186a77bc0c1292535362f98d4c9deb16c47714ef1a532571a776d89117293b9e1dc8b8f1d4246240b083ab22a93a8677386271d413b9e1dc91ba9dc304544664eb18a023b825c7cb6b171e3ac42d68ed494db57d45364eb1971e16242f58eb11d7a3b964df8ee49d632e3c2f58ee7137e3ac2775c4e714c13b9e2738ee68fff02e438988a71152049c1f387ff0acd3b9e26a83b911ea57ec05a92392b8e1c2c2588a609d6316247724b89971217cc7584ee58bfa18625c7cb8f0a263b52770c5ef1d613b560388a6c971f0ee42fe8ee5171d3af61b28d6591ea48e4bc695fa971f17ac30c84d507720eec22b8d65171e1b942cd8ebc971f13642728b8e9d7b13645ca4b6b9daa2dac75e85eb07760efc7708ee70c3a186c2fc85fb0bfe2da45bf857d1036166c5b94ee79d7a0ee4772c9bf1dc723d491c966911993b8676a8b6b1d7a135426c8d6516c53b7694195c68a270ee41df85ed0a263b642a24ed59d7a0ee41df8ed516c617bc2a192b31db31f3408a970c9dab296475e83652bea23f451192470f9a144e1dc83bf0a253af61b28011003e162475e8b631daa296406980c12bea23d447e89bf1446582cae38b6b0772407423e8629204d3b5e43b860924bd3b562c48ebd16c63b541b285eb16d216845b58619137e23d4afa8a589dab18045b485a11da93af675e8ed70c523b5276bceb10bde3b562fe8b6a9d7b3b5426a86291d7a2daa76ac5eb07723ac42f78b6b29ce186275ec3b90c3a625c4df87cd11ea48e446695fb2b8e045405a8eb78e161302758c3bd077255e42578ea58e163a8e05a8cdc9d430ee4789862324bd35961de83b9077e17cc2a1977d095e1f3438580b51ac93a6e1dd83b90842103c8d54e99807a5afa741c69d0f3a4e924afc4230cb200bc1e3895f1d053a4622987ab0de90bde17b94129d0f1bf438082809d07015407a8423011d339e0e893a6998f196c36449fb8de64cc499a49e786c61c6c2f18880806b197c01a49e38a8a53b42a3456d8d46273a015d0fb000700ac2b68ef700063ac24ecc81f0af91ade4df92168c63154c761456d8c6215b416582d31d6e1adcc568e87088e026a35bc13d1d1518c60018f368adb000c78182c90b9e17642a340039d0e0d241a9987500563cb4743856d10f60ee443c867b26823d1c74394530ada1a947a58003315a3a1c165804f2b5e110c96684750c62436410a89e71e923d0432b89d88c633a1ca29856d0d3600acc5690d91d3651bc791456d805662b474390d919ce278cc568e8705963a8474d86b708863a8c74382cb13c63a8474d86b7088616240159453078227ec35483df0ada3c74741863093f762b474395db1e820b2c4f18ea11d361adc76f80571d423a6c32a8755315a3a1c2218589000621d443b81bf199a333c7a585eb13ce331c0d0837d29c91adec568e872bb600aca29867f000621d443b8f291daa27ec35b8f251e56195c3dd844b086221047488f15037e1f5474c89f69d433a1c22493b513f53a6e01594591e45278e74394530d2e3cecc568e871d36576ca29869d0d463a8476f8f4702ce3a1c22192cd315a0b2ca29867f21b2085400189e31d0e110cc56800310ea33340df8ea381363a7a4f1c4751e3e3d247a083b30cae1be435c89e113c622a44eb87cf28513a860158f2c9d373a1c01598ad21b2339ea378ee480573a1cc56802b19ce112c04d4e8f87d615f2674c36524ce571a673ceb11d1d27e618e92de8d773b8c77885511dcd12e603287bb272e27e43ea402b89723a1cc568ce90056339cc5a86bb2bb63ce2673ce87315a339a015d8ad1d0e33a425c802b19cf3c6caed8ee280573a3c26a8e87005627ec2188eb0805705b4743867b30d63b3474394531d3605b433d986b0d563b746738e8f059633a425c84d50cfe000c02b802b011e23244ed8eec9d3762b474384b924f13a3e77084b91d0e62b4aed8efa99d312e474398ad1de6576c74b8efb09723a1cc5686eb2bb613544fd945321b20b2c7588f3f089216b42d88f39097a3cf4350869d1dae3b6490581bf108233a42728cee99cf12e4c5680f71dd608f4751402bb15a00ac673823d1d49339e0148e9b1d4112e66738e9f315a3a1c86c870b06aa0d2475e82450baa0d3c74784b89ddf113404d4ebd9d0e135467389fb1d7a112c74f4ee98afe20da76dc4e71801339e6738ebd9e063ac62e785d92b91339e26a8e8728a662b475884491d7a1a8476d8ce70dd61adc7778ee91d063cea777c78f1e753ba666a84811d59339e76d8e8728a63af43508eb1089262b47778ee90f1e3b7467384e71dd21e3c7439453315a3ac42248ebd0d423b7476d8c009dd33a1c75884491dd13bbe2d68eb09dbb01ecc2c4edb9d6216b47438eb108921c2c26a98ad21b23b6437587b69db30d541a482451da70a5c0b04ebd9d0e3ac42188eb59e8e12f478f4eb180f61c2c26a8e8728a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1d2492d8b68a5bf57dc7af52d3ad0a0eb2955c6251ea54a46c49861c977b2c8c3fe880117794a0e0018240a4ab045405a814e9e4b0ef41dc83bf0a5614a4792515daac2587a15ec2bd204b40947d75057acca26fa5f8c3612a410af601a850f05792dce1d78bf092cf000c1aa83490512090215ec0351daa190c31d83bb07723ebc4b382bd08b2115c37781ef1df646525b4c36b07590af601a8ed51f5e21dc15e8b6f09ca2da41d78b790bea497a5b4c0351daa259c15e8b730c1a2da42c691e29dc71c74aca4bb585123b8a4b3d8112fca27ec1c98f530bbe6044b2e86112606530c01180192fee23143fb815d075e2cdc5da896701ba1d542fd858f0252185c91989bca03f0d7ca98500986ce407a7f5c9fb1df7139477d4b09875e2c227afc3af15013cae2088fb4993f26144e14be5a96226fa57ad5f72ad52ade1b892a0952f136430d4a8f875e2f92546c393298527ee871915d2012604430886430c760eec011801900220ee400f93032c1251d407781b304a6506cbfb8a8d06d25aec79582bd13f6117454b8af501c6415a546c01f003203bc31d8011031e2b745478a8d156e021c0718f5e951f190c00c81b3151e3dec3cf8c9e951f2a3c05f80e31fd540267a985df0c22457487190090c7600640089811052e4c0c148818f24aa1e8404a83ab1efa2a3454780e314094576309915d053205828aed81106ce457293cc0e32e71499e14c915d864a5aea871c3af13762a02812c5f31ea540268048eeb09aa0ef41dc873f2ef9407e19383aca0133bac26a8011077a0ee400f80d11fff17cc2574eeb89b23baa54dc31915353fc626d8465290d3d4e43b94e09e8b1eac2884f4386e21cf44434f3f8d56213a52cc5f714b11ea625a87a9095d0296052963e9e7b136ca8e4f339422213a797c3191ffd3c861b38f209e57008c00c8301276d3ca62fb92d29e4f0dbc16c4f258bea152a791d26902a13c86156831905b13c761af96da9e370ab418c8f1987020c3206cc3af1736192431d80110772007c06c875115ce0324b0f901d205e23d423e8eb69e2f0ca40c082da9e2b587c94d861c9e1f1afcc054f0db116583a784c4e715013c1e1fe83bb1e3e0ee400c8011012e2cc2782c7a301b53bf6b9c898b11e53bee2738a749d6313cc30d4ac7823e04dc0ae80dd01f5144e979861485e3038c7f8403585e2144c01a4a59877a0ee4aa842f19d6200d417882bd00220ef41df801f1e0a1eac31187a50a0a29645b185dd10ea0d241aa800316f2090456380d50e46030c7554eb1857a3bf25b5c5f110ea2daa01ac0351e0e00d42f890fc9d4317c4326c6090c5500d601a864d0c124fc2326c8770c992dfe1449290806b3ac475082bd16fe1924321877b006a2e6c5f884db25f93ac615e8f089d430af47508b6f1d622f62750c2bd16fe1924321877b1df63a847588bf09d433ac454084e925f92dfe32486430ef618ec75087490a022dbc5bf875d1e8e1932750c64d0c92190c3bd8ea10a022dbcae68b7e9d431924321877b1d423c2601a8bd89d4357345f88ba30e323d02178c3b907760bc422b8ea11e0f21d43264ea187720eec17884570a02117400f95cb075e2e6c54080c11d5a1932178c2bd077600640088f0509aa19347508f1f1e6e3cec04b8a591d3e021c1784f05857a43f477ec5f11df70ebc5bc4ee7a2ba438c10e90089dc70e0c99c42bd9dce0af25d2d83b081e109420d91ae971318342ee4aa7880210347dc4a9b86ce5aea42ac03b10a90af61dc83bb057929b620c8fc28c9b0ef41df864c92cf2f6427e8a80879717bcabc43af806a0ebc0f0c3cb07760ef41df81e1170e188431283ff1e3e17720f0c1e107960eec79b84011e3d07861dd83bd07720efc0f0864d8c4e188c2ee43cb87760ee475084d503c20ee431086251e26497a1d7c03507760ee41d783cb0b1207821e5c03507762a9c1e5841707fe3b9c7e243cb954e0ebc54d83cb075e00d41fe80190c9a4f244b384051f9d259e1d783bb239d1ffe20e8ba48c9b0ebc54d803506ca1924321863b077619345c487ff11fa288cae3951f2a621c2c24296d92dae407c14a84050806090c7a981e720491ffe1d78b8906ca29b21e5c1b9077218744df88f524721ffc46695fb248e571c01880b50cc61c2c25883cb12ce22e4019910503022b3cb1f8a60954f0ebc1dc91bb07760ee48d8803507fa0ee42058ee31f792a6e01a83fd0032004404c83af006a2a6c5534e9b882610047df4aa79f9e0eec55383ff1f892a9e1dc8fbc95370ebc01a83bb07722a9c54d89bf1d36187420b840b23613a6e20d8e9a953700d41dc88f524723becafd95c7016a1c2c258808d15352a9e01a808d154d3bee1dc8ebd0ffe46ea76ecedd11993bd6156836d2a093b9e1fe8ee2875f0ebc76a48d1b0e6587a1d7c4d507723b9c46883ae9ddb0da4149979e875f18742c483ae9dcf00d41fe850a9dc7006400880969d6f26fc30e4d4d8516494a5cac36727e92e3e2f594f32b8d2e1e31486210c4a3cb492f4b6b8c16497a289c3bb003200441dc850708b2115c3748094806b2dac01a85ad0a2500d601a8ed494670d9c4b0c2ad0632534a1d7c3b9077e4acc76c8d4c806b2e3c2f583a1075e00d41dc88d1937e23d491c88cd2bf6491cae38115016a1f3475b43af9dce0ebc4df87ff91ea48e4afd84852b8d) (q (ReplayFast.packedGroup 6 0x3b0c2c09375243e3b7a595cae716060924584cb091d3e000c7658f4b1e76196cad989d7120200b40be4b0980ee4f82124cae71e962c0c79d88450d06162478185d50bb2109420f8e9f1e5a01b4a1095ad26de0fe47a38f411d661604bc4824913aa3b7c3c1825500ba067a581c87b10f219b49a392c495cf1a8c57394251d3d2b9e9f38ec31e0662bc09d8f36959f150475d4aaf90f221dcbbb4a8f802205bc43d8879081a100479d8f130d3619b43284a8780063b2c203840d08023cb479d8f1321fe56b475680331e810f2e34e887910ee49fc41e854f07d210340ea8f3a877b18d441943b99e0600440dc80031d9621ec43c85cf0bb23bcc04d8e9f038206ec79d8edf277a05bc34d95c11d6619449bc866d07724ed42a143b99e263d042ed85cf1e5a12b407a841708fa314a1d0c4e707410ebe28e85a10a85078600882450482029c9614155870e5bf201ac351068e0b5200fc6f50d2e055437840198032007c811847d2035007e2408485236500668f0902908fe46fa008c0191daa00d45c390e300323b540f08b6b09aa00441de83b9003e13a426e8b4b254e0f2c068873f2049078600c8ed5150e07841d784dd16f22d8ca62956a83c300640f04a8789d2138c5b74a758c1e55fa530c4fd30c1290e2f289fbac1e190e98480d88033184c00c81608387182444e40d986ba070a051c38d1145006606c801901460eec54340a382be3b5400c864314c2178405189fb14ea2b9c06c85ff0c3626f491b898b2a06290c24880dd0eba532a321c01925be2b9a00cc0d900320eee3089302814727ec0af8efb1da9006600c80a317d65f945b940a380322b9c1dd86432bee2a3c0518289155d190e4fd8ae7075e57dc5ec43bb803227ec1dd8bd113f60ebcbf28bd8877727ec0af8ed501b2143c97f40a382be3b5427e85e516e63a2c584401982be3b544fd83bb003220fc573864310ea2b3c0518bdf0bca6144ab98b0324a22caa567c15f1daa17940af8ed50bfa27ec77d8ae70c3626f44df9237130649d4afb8ba3159e2b5c59bc70b2aed190e0af8ed50776006441f8ae70bca2dcc59b859b30a22c241dfc2891e110eee06c80da857b0e045a2401982be3b545d7801901b21fdcb408385107e0eec1df8023057a2cdc307857d10ea3c92011c31925b9006657383690c86008c00c8011003e4adcb9992b89d4f17fca814baf8fee20fc57380d90706124456e96811d4e2b9c10380d909220a241c1836902be3b54bcc8b37175e21d41ab4ea78c8600644b2815716893a2e1bf9078975f004493195fd0e8e4d3256ec38305124a224fdcae706d20a5cbd7832713f52abe57383692e9e03643218383040e5bc4b6249fb82be3b544fd8ae701b200640088baf15ba2a3c59b8f5f16e6166c2ff8619137a48dc2de8b092f3202541d78aaf010e0c647459250977b17fc75845138a26525259bca8f0bca2dcc2cd9573075e2cda5d7d84915cd2e6e14c96c695cf26ec5734b5f822a0542573c15f1daa0ebc7af956515cd2d1618c93c49647178cc3e4b139f0606ec0e0913c95bb057c2f28ed481fb03f44df4a8196264382528c6e510d1292e1b596ee947b0e0c94a48bb86fe1dac07193568e9322ec440464986aa4a0a312c40908463eca15ecbbd16462fac4068bae83c3078476a40d9857a3b5431285ef01b214141e5873f07720ef456e84ae8c770eac7be462595022d2c5408a4b057a3b5401a80d90c9218ec008801f0c4a18840698a510ea2497c3a480c914791d261dc87491d5611f47534a51852e2d7a525ca4b14a217ac5408b9a94a317a4525c011003e292c5a280d314a2030415e8ed509ba1d225afd25f06920d54001823e96970ebc5cd4b13a22e06f48a34acf974603045434a4b94962b3c5408b72959f0af476b4a81857a2dac76a4a4b857a3b5452583af16d62a02525cab5075e292a55ac379310d292e15e8ed501b203045cd80bf298a2b3a3a4c0350c5200d475486250c42497a15ec755156a2c4c2f298570eaa0af455a8b130e92292c2f28b450bfe285430d832f20ad2c6e06e9738949729847838a508e931d245898a4b01b20a448b64b13857a3baa55ac0d913f60af45d184d9057a292c008801f156a034c8134ab581b227ec54382bd01822e8a525c5fd01b227ec15e8ab51746292c2f28b13137e23d45af835d2bea2a1a589c4d50c352ad62ff887114960af42f284d50eaa615c50a861b168a0df44de89bf162648dc4c5889308ca133c264894701ba155cacb8b4a94970af406c879b0bca1e8c3cf84d513f61d547848ab50bfe285430d832f06fa26fc58d88f52bea292a55acf0906ce190c00c8011070a0eb45b9832531362ad404a8965150e0b2ca2b4f0986ce3cba783c5e130ad2bd61be8a148e9303644fd86490c861e1215ec0d915ea0af406c89fb0eaa0ef41dc8b730bfe1d242f28a150c360cbc4df88f502a602d47ff474981b227ec15e87550c92190c28187490f0929667de925b1f891d265b985e5075e28545408b7906fa559459b8ae71e0e494215ec0d909aa29641d78f0881b34aac76a8faf1fd61d247d782bd0b124aac76a8f530be63d4c2fa80d8a5573ebc95582bca4b7100c7ed5025875e2f6276bced50bda3b5a5b4c2932c4d1d2615e8b871f5e1924321877f204a007c00880d302c2081c1c888770c9218ec1b48289048a) (ReplayFast.packedGroup 6 0x216a256cf0304923c7c0378f3b00c605947a583cb08ee3cdc1a7835319c21ff465583170d3611eead283f488ef3b0c7a5834f06a6103c5478e9f1dbe0c5c0f782e719550f2e0b2806300de3cec1248f1f1e064bb476f81a119c21ff49cc890d12020f2c79b840f150e3a7a1e5c06300de3cec1248f1f1e060f2c1fad37116610f2e0018ecb0a6e14e47a496211d750bf643c88770d2e20ca0b2c2491e3e0f84031c06f1e76092478f8f0310ee018c2a782ff02ca3b7c0ec98b1199e5b0466541659e0601bc79d816505f90bfe42b885f1e96154479b42fd802201bc79d82fd1e8e1a54031854f04923c7c0018ecb10f621e443b8a95199e1944329866d1e2611ec486939905c2203441e8f4a85fb01bc79d824910ee1d540d08ccf1de63ad43ae8f2d0f5633220d0c06f1e760594781406380de3cec1248f1f1e06068417e8f470d16018c4b9891505fe3b7c032819f1de607ac43b876b199d0bfe2ea85d925da161c2bf88591d19018e9a283e91dbe018c9768ec285fb00440378f3b1e06000c765887b10f21a540b28a9526f219447a4866d22223c4a0d0c06f1e763c0c662816583d63bca037c2491e3e0ecc78180031d9605942ea88770bb2196c17e8f37081a06847a3806f1e9615f42a888451c6a38c41fa8cc506461d743b1934f1b7901be78180031d9601bc0de81c11dbe25a474f406f83423d1c1248f1f05fa3cdc2068f0310ee01bc7468edf315218d417f883705c20c04318931085ff092478f81a11e8e0bf479b840d00063b2c77986851e0617542ec854f0afe4d144568477005a3a7a037c40d0d0a000c765865b107e214c3658f4913ae2754480932d2c420f142638ebb1d863acc086830100de242c09a8edf0a9e25a4adc8e9e8343092478f82fd1e6e10343428f0300063b2c43c85d510ee17640d08edf0d420f2c50d82ff12d2214c41e8e9f1e92153c0e095b9270a27421e5c01110f6092478f82fd1e6e068476f86a102de103435585d50bb23d2c2be8551108a38c46c48860834310340018ecb0cb606f403281a11e9656cc9c29396834301940018ecb037a1034342865b0d3a62a441f932f03422754170932d07950bf617e8b031d3d0bf678182fd10b23a3476f83f504923c7c34280031d9600b420898a90c6a1a747a384bd1e5a11dc98295b888ef000c765887b10ea25ac4b8890113b6271c66382150f0e1e243a58f4085fb0fd41248f1f1e0617542ec8f4b16063a7c20882fd1d86161c2ae89cd198a12b476f42fd84923c7c5818e9f0822000c765802d1e960fd4342865b0d560ecc0b2887510ee0bf476f84b726ca331c59e855b0f0e0b8423b939926223d0448689150ff61fe448086331c8a1c4c4e344b7882201640018ecb005a1a144ea89db0f064cb446484b72b72023c2a780e320863aca2adc2491e3e104443b855b26221fec6e3455b8822000c765802d0d0a196c40095b920ee25aa23bc0031d9621ec43a9723042a14dc8808f1285fb000c765865b04923c7c781887705fa11dc256c1d11de511de2088685199e329c40687fd270e56e21facf0300063b2c0e08b2a84930ee478182491e6e0fd423b8f3b0d324ddc29c95a51d863aec0f781371d3d11de1fa8f03095a11dc79684231d3e01b4021809903d23bca23bc2491e6e0fd40018ecb0cb611dc75d855b1202275c48189e515ce3d2c75f8f4710da128c35c8eac90db1a0c0018ecb0cb61aac43d88750a6e2cf436397890f0e274c7a046b980063b2c32d847509423d0410e86b890b714e475d455b80063b2c01b817c895b092479b83f515ce3d2c0018ecb0a6e14e47a48ebb2bde4b3cb10447787ea092429c8f3687eb092479b8ae71e963c0c789885b16063a7c23b8a271e7612b41fa8ec2895b04dc75d80031d96199c29d8f49208e4a3caf7447ba53e411a23bcef31e5a2c0c74f885b1e26092479b8ae71e9621ec436887510ee2d14756895f199a333c2568cc308f611f423b8f41047256a43a8874f2ba6322cc4286710f3a3ceca8f8ec31e923d1c51087bb2bde22444a489d50216156c49b44ad9e5a216c5818e9f168a3ab44af80031d963c4c333803b15ce3d2c43d85db0b9e21d423a84ad288208e4ae9929f1e76275c34192bd2bde1e1cb918f4892bf2c0c74f885b00063b2c789866700762b9c7a58f0303a207ac76f8f3b0d222d2c23a895f257a3acc3c68ed11e8d2d2e5738f4b1e06074476f869103d63cec42d8f1304923cdc43d8875169611f47a082392b521d44c4286711d862cf4a0f4b4b80063b2c333803b10ea579471592bd042a1e1c38d874f1e812d167968f130bb6173c05a80f708fe12bc6294b0396063c0a42dcf131e06216c79d841d16573a7c581d3951de5216e78982491e6e3c0c42d8e9f082e2b3e7968a27a76a3bca42dc69904923cdc78185cf0bb201b40f793e310b6152a124cae71e9617541a783530bb216241248f13159e3b0c2c08555243e3b7c18b82e71b7a106420d8f3b144e3a7a567c24915ce3d2c56794471e752b3e0018ecb1e261a0c4228419264657cc4eb424995ce092435386991e762b3c58184251d3e2c26021932896072b9c12486a70d322c24567cf4b1e76211476f85890baa0d3c1a985d91d86160418b855505ce376409c8acf10c109262c48ae71e96000c76585d50bb22c0c79d865b049256cc4ea87831656))) (q (ReplayFast.packedGroup 6 0xdd406a904302c258fc007801d01a233a4b1b92470e162b2c3e68eab098248f456283c115a602242718cc481ab410c06a81608d77178ca6840d58b12003c0b9816d003a17b406a82dd0a92151c91e836f0ba2495c4e680d10d760f34c119011172216545c146bb8c8a18f40b7800f002e05b404b83dd03ea584c37640d58bda16245a68bcd227e191431e816f001e005c0b682c70fe6035404b81f50dda1aec303851d0a8a584c1ee46bb8b12191400b864f1072495c1fc89cd16821aec938837301492d964a888f52c7d2d065d5859d16c927365f08595176103565e682c70bda16245a6913f2086003c00e914524ae27342e885d924e20dcc5a08f4b01a92d06755921b300a2d024e6d13f00422f3400b81350c8a193c41c83fd0fe60b1c0dc904302de003c0b6801d0a8a34acacd80d53046486c7738b410186400c7fa89cd2025495e570859515a5486e43b839324e145162f6864502de05c4327817302da181c28e91452af92d365e6913f16994516acd8aaf0afe20d40ac9352969b410c55f800f02e200745a680d1017e451492b4b4da08660445a68abf001e007406880bf24ae21dc90d5257961e2d4c322864f106a2d6c3fe9012a437182c32281710c9e05cc1c98357058e48f441c88a0a28b21dc1c993c0a27f0c6c5e65117802e0074a3a83012df143863029710a08f178c780c39f12ae261c1d04bcd9e02486cb419753001e005c04b90470dd2114c53b92571799411eb41975302de003c00b816d012e11542268441227e45048709117228a199c34980650b2a4dfc823525789d2450a90dd683001e005c9f251478ae216d2508c39b14222132821c385208544f629384a8a223140cb4750439de6410a880c7fd166543ee22384510a91438e44c878b0c352e2e5c58bd50e3a2e5a5c5c7230e362e2a85ac21d21d1420e007801d01a13d360b7816d20063d340dd8ffaa0870d9c938503782da43a2812c41525791d1e3a38371307d2bfe0b78017004205cc57f81349cef571473b4f0182de003c00b816d1e025d4a78cc16f02e63c6280dc95101b13fae53e80d91f5f0de44a78951246e23d4b9f8b972c26537c5ea4f5f802e0074b0480ee9ea717b42d7862a9e9714043154f498a0e18aa797cf0324e13cb61c78b069e4b15f42bf87f7023e4d5278fc17302da1fb416b4c9f993e0e7a5a0cb8317222d04b0b8b9e9e0f02fc5704efd9032204c3a495fe8e131ca477e88a30b92174c95083470e113bf61a1834d254217343844efb91924ba244ec82b11393bae26d94ca9dd31a649f74ed789be139462c4ed5834a4b72768cc7918fa1ff461c4ecda6ce304460b8719183522b685a9083026e3e9a140c281115a09ea762c0ff2aba186a74dcba531063a6c75fcaa71f653aee2ad8acf0d2a115a75ac2812dfe25ca758c0130012034a730ce6111993aae2f683cd254e16b42eb85449d530ddcc024e8d9dfa57d2731c60109c60f842684e318e462f6207dc46509ba23844c288bf01f61224265807b07820f7c22e4e278112021c9884d898b1e1862689c62f1141332e41588250ab5331e2c7960a998b0f842134c9fa61218625f5d4dd244e03625efd761001a4ca25ecc35f29f51f161ab87c511112f4630488c4975f1c2c56b4ba386ba3c8c06c4b8791ea48e49264b79822a389a5b9cc9f090d2276306889c96df23d491c88cd24ae21fa5b5c36f111108ee30485f1114218bc4514231846208ec1ab4b638d2e1bc4376885703e12d2e26d8a12968b01c45344b3d911217244509271060d2cc616d90d909812caeb2b955a8c5f1a7495086fd0c5d2c0e40e961495cf01cc9634acf8dfa1a7c2ad40f981f2486c0a9489fae7a57fc1a2834325ee227c3b88748955f181c94e4a9590723e1c41940ab8dfe02ac239401180226092547c0112d4d2a1e0089728944f0044b6a4a1b802236224edc0112949274e0088d128fd300443f4497380225b7a4b5c0112da5257e00896ce926f004481b491580225b8a485c0112641240e008976c91930044b3a430780220c1a456c0112b6d2246008951091170044b1148178022205a436c0112805216e00895828e930044aba472b80221caa2c2c0110b091ae600893488d1700449a0465180224c4a318c011111518be00892fa8ab7004432840258022009225bc6ed0de61eac0f844ada58a18fc239447b86ee24b4b974005800a1f5223bc06d28550fd618e92dc8397072c87d43cb8bc617fc3a443b9808a4d7a18ac5d510ee1764b938ee885ff01a49e442fd808601aca0742498bd6621a0d0c0031d9a3b140dd8e8882cb05946c9875d1b3105963b587611cd101be31798a680c70ee40378f3b04923c7c78185d50bb2018c0b2885710be0bfc2be8f3708ee103c2008e9f1e2607bc021831482cb018c0378f3b04923c7c78185d510ee17640b282fd03423cdc20784071d3e3cb40f7943d2baa1bd467a98430a0a15f42c88e62834306840378f3b1e06092478f806305fa19b42ea88770bb24fcc7a583cb1d86161c2ae8ce485fb3c4c1ff84011e5a289c79b416580c601bc79d82491e3e3c0c2ea85d902ca1a5c55782fd060215fc0d0847a82cb018c0378f3b04923c7c78185d50bb205942be858703420fd41e5d4071d3e102c56741659e960594031806f1e76092478f8f0307963b0c23b8f37095a07bc74f8b31026e) (q (ReplayFast.packedGroup 6 0x1fdc880885382665fb2401c17102da2fb454185eb16562bac1b697ed156233a44019886858b0c742f5835d0bda1fb448e8b87022a25445d18a8d2db62ce2008c163058a214c1b980110c0e14742c088a115630dd41bc81331671214e1ae881b87362f144a887cd11ea2d3446642c582c60b1417dc37906ea2fb46628b32858f1f345a642c58c0e14742f6835d073605c453e82c510ee486c1c985dd27820b1cc3342c58c0e3ebc5f6413f86ba0c741948b33155a0dd41cd81630c0e254c475851d0fda48f42c08115023e04fc0438a7c8023058c1ae82fb063a206c42982c517da00449158bd48023058c3038010858b181c1628011ac260042513cb9f11a22baa162c5eb02e205b41628bdb16722a441ba8aeb17b2404cc4348038e164102162c803058a48f217dc16315a60bec51382c524362c7a513c607247a0b1c90d8feb17d90bee0b182fb1562486a17dc6450c9e20d417d831b144e2cb64018ab1858a0b1c91e4a278c8a18f4377800f02e2005c00e8be715622f6c92d86bf15d63cec1b68a26963f2fb457fc0d9129e48dc302950c95a7058c303961315a6004632586450c7a193c2f683af00222e42569c6072c26192c322863d0c9e0b342f6851d17221514008c5070021291e2f5835d073a1dbca68483386da0c320b1c16324360db40b18833148e2b4c2f5835d072a191400b80210c9e05b41cf895111ea48e446695fb10fe04543e682db15fe0a8c14f831b107204d4b40827104a52bfe322863d02de003c00b816d01aa1bbc04a8f7b2b552b4e32280170c9e44fca3a92af1072036c00b801d222e03bc8c7914b20b61e8c25f9194952358b44ad4a7182e605b49ed4a4782c6291c3048d9d002e00847af813504a5291e0b183930c9e0e5443b863d0c8a05cc54780db0c12367441985eb001e005c010801d01a2291cbfb82532a4a0354569809506ea29c454880bf1e992b4e00785eb002e035404a922314e305bc0b6906f1511291e5388a4714721c6c1ba8bd8946b2e5cb9f8a7c9067058c41989cd86da486a419c1630c12191400780170c9e00745728833146a0e4c4e6913f2c2622842d680ef107229f40688097222e2f024e6cae5106627341898bd502c62b941cf895111ea254c475895511c228d41ae814d022a0e4c304800f003a29f40688eab09d22dd4563983294cb0c6c76a4a3586ba2e5cb0f80c9300a3aa447c8339160e249c112913f171520ce0b18bb1002e00845818135166620cc0948ae5001e007453e80d1017e3fd2419c39501b6094c1388f5f053d1dbe3e6895116f20b6a186c17302da085e16b8ed905a9058e0b1864502de193c0b982170fee20f418e8f1f06860c343b78bed0bd63c7c1b6925715d51dbe78f836d02da0b945d8860315ca05b417283791e3e0db41a1816f001e05c400e831301a24014b088157129e3fb491b889b0eaa09541428b06862702fc53e42e586f20d742f582e4842f058c10b83290042005c189813502de003c0b6876f06da20cc5998bb117da2ab44068129213e42940dd90af281e35d2419c80310662ee2401c379100520ce59c8ab1025220cca418087150520ce0b9816d022a1fb416e476f82c6085c1948021002e0c4c09a876f001e005c04a8833146a2ccc556970714f928d61bc835d0bd60e6c4a7923729362ae49118a4690672fb459c8aeb16822a0a401c35d02e605b42f58bc52ef62e8a3b7c16306262ec458f8ad30bd60dd49118a64842f008400b8163062604d41ae816d1e3e0db410b8bb1163e2ee42f5837505cb2f143b78ba2842f0d740b7816d10062fb459c8aeb10de17ac1ba81292172426c85182e5072e253c4a8894511ea085cc3d480386f20d740b6839b129e254491b88f529362ccc55c8ce92bf60874877431382de0c74189416386ba058c596883306f22fac51a8be11756180c06c8ce9178a253c32e92371132543437c8809100659fa189caff06252fae419837924be2fac5d8525f90660de41ae817302da17acb0b8bc517461f3408a82dd06da2b4c5958a6491d3230c06c48338c9e19144198bed17722f9c0b8816d24b62bac47488f5247257ecae39013816a1c2c80948e986ba05bc0b988e912a20e6c1b9830f062e047c2ca81451506021c18d8ab0a4b717ac92bcb2b15052cb61ae817302da2cb45f68b3906ea48445e289510f9a23d4466811505ba0db4575963f15052cb61bc80d9129e48dc59694dd294e2c7a596cbab29362cb2880d10117c10b461e68d2b05a2628a8a2c6092c2544fe304954ca0270db412350118bc60e82806c60b27e1400e1af966b10fd3c1e2f1977299db166cab94bcd8b2a20044254ae19faa431c09b909281ab03545708bcd063628e45238ced137629f2676c37502da33a42f590b5310d33161c5816f02e604ccaeb4b918c0e16843154b4d822a48f2570c0d520862932562c255223503565e68329179a44fc5a680d5058a2b1408a921b15c20d6c1cf895111ea2e0e05f814c95c32ae4575837506ba1ff41cd8ba3129e16dc6764ac5822a2b84596835b29d2254447a8f07029903560b9816d01aa0dbc3f982dc81ab035489f90430c8a003c327801d158a2f845728b3302c2034405f900d0b4220e45d8880120252d9690d8bec96832d94a744ac5969a44fc562965915712b2e28287b6958b2d341af96db12aa25ec4a8923911ea) (ReplayFast.packedGroup 6 0x5c40b6819524c63a94918477d946e193c54989bb00222a8c8238aac8c9f058c82144bba1ba12ec89d81bb1fad12ee0e081bd1f190c4e89690ef03763ec2186d19f225a06f487741f78bce2f620b9cb131f06437c0df911282c726ec189801102e6058c0fb83130c9e0c3454186053072254491c8957130e0a2c51c951f14ba253c91b950d0fee003c00b8a690bc6469430d8f070b12135425d87cd1086295453b86e510ce503caf5464f86260c340fb89bb0022193c8238bc68c9f26ec00881f73072255c4c3901100e1192e30385a92c250c4e0b9816305220a2c55f828f152629340078017003a034405f8095010e3d62186c1732c12058a0fbc17302c658244dd8bed02e6058c14889bb16ae07dc0b98163052226ec5ab837905162b94b08894f246e0a3c5568a7d02de05c42ff88990eaa0c3414280dd09ce5aca186c1731376092c7964163861a26ec1898a7d02c62d5c2f28f00861b0c3418943a9afee094a189cb4502e60e3c0b1817306260a1c1d4864b0c8a18f44af43a9937605bc007801717b63b7c1d481bb1e050ea60088a92862726ec0b1819580222afc5a78a4d2c722d5a0b1c1731376191431e800f002e0eac1d4828d0512025478f86ef02c628dc5568a892c722aa20b9cf2f139a20cc53889bb02e62c3c59c8b3315de2c9c96d8011129e2c9491b8ea682e705844dd8a71139a0a8432586450efa20cc51f82150c9e00441898b5b032a05cc1948b53106a48324e6c9cd147d06564198a3f13762d5c5838b33052606540c98aac906720cc1d4921b156120ce41981609563192c3228a710efa28fc1d583a507523c640ca815724e22b647a38255156120ce538883307560c6c1504833947e26ec0af801110662d5a538ca3f139a28fc14b89bb14e22d6c5858a8317da4b6c4ab8987002240445e34a71947e0a5c7598af1052e26ec5ab85bd145223d491c88cd248e04543e68a709d6726ec0088ed3147d3ab62f68f4895b33acc9384a3f801e005c00e8a3f21062b645268abf15e2034405f80ef01c63fca56cc00f003a0e941d4815f24e203445348ead15b1420e51f830d1376003c00e8a7d16ae2b941d283a924e20344756c0bf1d593cbe1d58f2e9e073a7ca078f02861b184c0b083ab07520c3251fd083222e26ec51f9047160d420e88b89bb210628e48238ae4a10726ecc078377073a253c494911703fe5e4490a85e317b21c2c88b8395053e26ecc079083208e429290aca7d2cb62fb288bc9bb00222d12852c5e30c2628e451f83770bfa2f6498687230976429452e4f2f874a0ea4797511189fa258a7c3c36d1f0d44064758953073d42be28e85a10b014296a648a54a13f14742d29381313e15fa84dd5f52ad234f2446c5f7111942163da86fd0f6d416e3fd94dd0b2a528a827c6c1011610b281bc189150d404e07680eb004a276cbe850058dce0a3c0f9c1f9008207ca0e7c079039d3fd603c94209fdb18d41ee47e584862fca366c5f50fca57fc39a8729111221841a286cd2696156a7cfcceb1f3d3fae2f384650b8d3ebe43281d510d53e2e30596129f0b1474ac74f5f851649ba7a4c5ad1e91127e24f84930a4e17727a6c00d001204d277ec3632ced227e77e87e5113d3b5684281371f513b2e90d923e9d230decb804a2589ce28926bac5f3222108c600182308397000c0e54aa7881e2a9a3ffc4150ffd073e00181ce972317b45c84d13807e506a557c5a1155d33161b4904e80470e0401143af8bda0eba48ac1ed1d21199e33393fe893b0d3448a40ab893a02aa324c3490c912fae0b7986a97cf1cccb364be18876508a5edc0031d952f561b2924c8333059c0cc4bc38be65862179c38905e52ee61bd96908cc31a943304bb18cce516a5d5c34b30a52e7e33497d2972f000c7c24b8b80064c7a5bcc37f2f01240e18e8902836b000c0da4b7580063e2a5b2c2992ddd2d361b897a8922b0d5448a4b2d8c1a332c4504b1f86d60e1c58bcd1326052c061c394c292630ddc2db85bb099e24c44c8833312b12bae0608cdc95a75f8c50a4ab98bd2621a558cb010eba2c2a51ac16f206e447c0de9178944f0d7490a4a2581c6611a457c5f10c5520be38e948490070dbc56d476f89ea5d14b9f463bacae5cfa189cb4f15e21d7c5ad42fb91864842172c75d09b62892168c35d0bd205420fbc011178506560b78369074a3b7c938417390660c341b38abe82c705bc0b6863a827f064c0ca88ae8023058c2d08163002204fc0fb816f02e605b4172830d05a20d0c187882f24b62baa168c16d05ca0b1455c8b3911a22a4458b9145164d0b161ae83752db61dbc5e241f7827e0044419413f8022058c0b9816d05f604fc16a811503ee0d740b8816d0736254447a8a35029a02d4123873f17aa48ac5b241f785f60d74572839b12a223d4189814c827f058c008816f06860db4572813f03ee2cca09fc349027e2f840b182fb0022181c1ae8645002e5b6cc028953172e23ac2f7851d0bba0b449628b7529aa15f42ce811f0fee28440a28411231504fe00881631e3e0d0c1b6813f15ca0bec1ae9805172e181cb098bd5298648ac5f6413f80223c7c1b6834302c605b4a61813f05ca2baa09fc16300223c7c1a1836d0c0e05b4a6182e5144e584c5ed96391505004640180110fee058c162813e9007058c00887f7156251d44014ab1965a)))) (q (q (ReplayFast.packedGroup 6 0xf741d74ad987e652fc56c4a3b91d2182424080d50bda18ac26a947501b652fc3d18a3b16ae2c9452b4b578766164c8ac4a3b94ce28ec5b348e9937623a25a9cfd523824e448e94b338b222d4a566c6a326dd23a6474860b0bda12045e3862a91d30edc5428a7f10e218144748fea89032b3424080d516fa28ec54244818bda2ccc304887708ea03541d883b301b62ce43b691b10c52149c8e785dd08e6518c005902125d612048eb4b39a6da51d2599c95701aa2c3e5b68a3b14e52b663b881c2884f0ec41d98089084d2b362d785a1159a0de4509963714cd2b3606a8b7114f228ee2778b2491df0e7c477883a9313136c264495796ae035451d8988929b25344ab4abb90e20edc1da8aba931326245998acd16ae17a44638a79150a585c5d18a67131b04544c64abb8c0a2b624c4cb571312035451dc4ed14ad26261c98b3316ae17a41d883b5159a08ec58783711576262424480c914752aee1ae88c311fa587cb6d8aba96670ec41da8abe9627595cb0f4b0f871a2b961b7823a959b2d5c53f448f86be136c2474a138b2a2d6a247c761142503562478507159a035426a8b130a022c945c64acd891e141c28084d501aa0e541d883b5159a297c5728a85161e29fc1af85e716712c3e1d885f1169a28ec064871d0bd2122c4c488fd30812b963028b0e959b2ccc2f880d5091e141c28084d507620ecc5928ae5169a2b3406b80bf204210bc80e4b3381aa2ef4247850117da2e645d088772c722b3466592db24222cca665c5eb10de0edc1da894f12a2266447a92390c02233492382c717092fb606a848f178f13545924bbd86f22d12572c35d15ca2c945d0922b17192e3e0f581e908c12d6e1bc8b5296af13d45924b53876e0ecc30187fb213253725a7c2ad1bc92d16a6f898f164d2ce638c94f32a612cce58c925115ed2cb635f808702ea072252ec3cd14ba1f34b6698a30e163a8c98d4b078bd60de41af886f076e0ed43018999129e0e6a560c37906be2e8c1638bc4891f16b480640d582be0352243c985091d035652780d5090e18242d693f0890f057c2438b5916ba181443783b1076e0ed42f5899913022c1c5a184dd15812c1e2f583b7076a21bc4cc88f308ea0d942f595fb02a202d408a8b06964f18141d983b50eba5cc2560c0c1091126363f9923c890f035430585f10b5a18aa06ac4d50a02141c06a815f07660ed45ae8b4316a221c4302875d099226342f48a7081ab141c28084d502be03541d883b516b22d0c5a885e70e32121c4c488fd1c2503561d883b50be203545a18b5107262d3411d8ac10bd20d6438e8487131223f4afa4b2587620ed4b9f85e91ded2c7e3ae84e926ad2c5ec36956e9627141c5394b0f87660ed45278a7315ca2c2e6a0875d2979266e4cd8488960f3aac5a14af19e422cea577c5ef1e952b965728b8d09d2297a572c4dd09b629ca56cd4a129bd2b3e38c95c6957f1c645c74ab1871a08ea556c60f29a92aa61b3934284c7069419183892ff6098c1424aa3845e2dd2549c72b02b92a260388c7a91db021c0a288ed02010ace1038345056609047af804700492a0e54191c5080a4752541c41d082246c253ec2ad1e4d095e1bd819304ad29de2f38bbc85f70bec5184a71876a0edc4a34a6986ca4ab252ec5f32e1a491c08a8a211baa4dea3acc28728fd09e613c80a72e11016e35f808729b61e540a280ff0392071c427884d0df21d6402d8665317129561c0828d26b6553c0d283510fee5abc13e421d93e2246c47086bf010e55c4a6d821d0391293619c821b30f128fe1bf84e714731dac50a49038bc22ef22fbc38706d617dc4814a378aaa15448594a359f5206ec8764a1b840e0a121a5c34b24e527fe4ab8987129e48dc1bc85ff0bc6438cac841f78e3207da4edd4df09d249f24e9c4fd2ac5273e85990b90aa242da4e6c69721d633ac48a49058f76210c81a417d920a05f24b9c1df2099242e33886ff0131003e00790128d9b003c366489f801e227a481c00f162d23260078b1e9123003c596488b801e3bea436c00f159d219e0078cca90b7003c75d462f801e18ba11dc00f0475078600781e08adb003c2b64833801e52b240bc00f30b91fa60078a1a8efb003c4ed4661801e19823a4c00f13a51d1e00787e88e57003c4b94651801e242a327c00f1205191600788c88c7b003cba54307801e0c1a318c00f11211616007888a8ab7003c40b44b9801e21b21e2c00f10b50656007874882e3003c395416f801e16120b6c00f139d058e007865081ab003c3184099801e156a012c00f0049005e030939a802335d42eb8d2a801f193c0b1914b001e00440dc816302e2005c77993c2802f003c166883f002206e40b1816f002e05b4874911f146a41bc0ea91810cca217c9f18441230645cc1fe84b922bd008609c813d1edd003e00881b902c605bc007801702da42048748a35229641bc01b8021107e217442b9181230619943dd87d513fe4b2c04c83fd089a4e0c8aa4021802205bc0b1816d20de452c51a911f21d206e4322863d002e008437993ad07fa1154220915522e6457ca3480650d26257499683c507d24e5c858854f278e460a008c64f02c2058c0b681710efa03540088371047e1d1c6a7401d8c0e4aba008c01102c61df406a800f02e205b400e92312bce498a008c77d0022057c4dd8b5702c6) (q (ReplayFast.packedGroup 6 0x219c4bbc60d0a3a0e4c1e2968102ba161ebf685870b4651c24abcbb316022d62478c5fd1fd1035606a816091930ec41db83b51e223fa22b0d62b1355157e2fa88c8892b18442fb444b967e2db45b08a0f16ed11262248431086a10cc7e8444988963f042248fc28897112c22691d0885303540388a6a884f064c17740d5884e10a40af8b5d0c1212545a480d5167e0e4c4ab8a4e884f057c4788871092a10a406a8b3f16aa2d2430184271686157c5274427892a10a45a486030b5e035459f8871076e0ed4305961316a215845ac85eb128e25dc2c98a4f09f6109a2b0c60b0b5e17b424a84291692035459f973d0c560d0c52784d50ac123c6214815f11e217ac4dd8b5892b3045479048f1892a10a406a8b3f1692164443883b707660ed430187fb1349157e277897e892b1684214815f11e22d742f6864d02be10a424a8b4311e22d7406a8a810a1912560af842911e22d748a28b510bde266c06a8b3f0c0e0ec428e8a4f01122a341c98b550d7a16742af849512b22f8406d499b82be10a44788b5d01aa2cfc4cd8b43228a13845a8499b82be10a406a89a3167d23c621480d502be2cfc4788b431336268e2778a4e9337057c2148a4f02be10a44788b4310e218144bfc5e912fd23c6214815f0c0e23c4b098b5091e310a40af8a4f02be10a43028b270eba23c445f8b11145a04cc44987f72fd925fe1d883b7076a03044cd497588da02624acce9328ba3eda4a6c8cd0bd6513a478c37d1689157e1d883b323a246b433684cda9661bb2240d101306510a606a84cd14ae23c421484cd01aa0e7c4a789a113162544305894d09022d841db83b3076a13a44ba8b7d072625645b385950c02157cb9d84c892b3035403185ef0a3a177423682c716ee3a84b0e88910fde150a163d23911ea23341639246929b162421484cd01aa0edc1d985a116ce2d6c5be94750fee0e7c4a789a10c02157a478c0d5099a10a41db83b3076a2db447885890b422d9c5ad8b7d28ea44fc06d8a570fee2bcc3aa86010abe038cab684d291e303542668b6d0852133406a848116c245145be8a1316ce181cb0944cd885216743058429107e25644a688f1099a16844bf86bd14f125fe4a68a7317ba25fc5d4494d89c2138c53944cd92b225342668a72929b2564214883f0d7a2a7a478c8f1129a29ca4acc5ed0c1612044ac8a41134614745338a49129a584c52f494d81b225342134a678c16120443b913f228a036c2ee862b15ee297c3b684730f46038c05790549347182c2408a6714920e4c8a28a5f13462e12524c0d5174229245424a678852120406a837916662e145338a498112141424a4a418bda1354315495988520edc1d985a11492138c533835d16b618045429475227e1fdc520855f06ee25644d54a498b4218a421480d5076629245338b5b150a2ce48e74a498b42182c214848115562e145ad8a4895571684314860b01aa0ecc5558527239e55141f992c70d3e1a6403987ad02ba0d3c2534aab876246ea54fc3b1076647cc8e993a9238129e63148a78899b022406a84cc9517181c8574a7987620ecc8e791bb2752479a478c4e112e910a624088f1085216bc5c94a4993460e4c5d0442991e216bc214495789c6268a214c42912ae2f8c4d3c36f2e81255e4ab8bad14f203545b8860b160e2fa4271897f8c020e4c2b049578b4223c621484810c1623c4b098b9291e3182c240961311e22e145468ba1118e28ec5cc48f18902182cb098a5f01aa2d840448593099b0ec41d98b52892b0ec41d989568853125406a842914ae29e42708975150a2c0c524860b076e0ecc1da8393151a228ca398a670eaa1fdc3008129099255b42b44429892a13a42148bbd0c1603542668b71165e2fa41c589a326322eb2266c60b01aa13341c98a8d16062c844d18b14899b182c06a8b7d16760e2c4d18bbb0b523e12214cbbd06ea035427483b1076613345b8808906ba0e5c4aa88e112f6040407f8429016a02fc07186c115c62c14555868b840e0a1c93144cd86ea035427483b3076a13345be835d151a0e5c5b380db129e18043aa898b099113361ba860b09d212041d883b3011223c42668a8d174217bc1ae839712aa23844bd810101fe10a405f80dd01c61b0428e8aed161a2acc1c78207050e4ad413d9285250e562434544cd811212041d883b3076a2e145dd85ef06ba036c1cb8755129e25544c588e112f6133408084270852038c05f85890d822bec56a864d24ca2a7a478c0890b2604a4213814511e225fa4d1c6010ac125d630283b3076a2c2a24acbcf0b5e29cc06a8b6d09c629cc4d38bdd09022e342f780d516da1814305862b092a2ca41c585611f0a2ea22b0c3b707660ed42c9842712ea262c4d084cb154a158224ac87101aa2db41db83b3092a2ea42c981291346158224ac481171a17bc28e849517ae28ee2f58ac0892b21d424a95fe9347268c53885eb118e2f5a4d3c481171a17bc06a8b6d076e0ecc32684d528ea2a343fb8ba90b2618042af842712f6269a4abcfc723924e448d9448181aa255c2408b0e91d30fcc963863500120f72240ca3b11d212045c88a81a8ea20ac06d876d104a02641c986092a9a4c644f9887708ea03542f6851d0bba4be400580b105c62a042a2816d24792a062f6879f0f461e6c23a80d5278240f49189643150251440648a8a964b) (ReplayFast.packedGroup 6 0x112c63084d908ca2a5c4de89bf1316266447a9239099e233492380e501ce046408b87bd116e146a225c44b18de139424a44eb816a1c2c9704495889631bc1258011076231d406d87550bca186c4df89c311ea48e44f888cd248e04543e6849505261e545fe86c10d7e3154b1e8c70892b179430d89bf11ea57ec05a8a690e1600441b483b118ea036ca3a96890489112e125801106d20ec463a83930bca184c39f82972d760c9c54d83250a6630dc4f98bfd0c32064c4df91392b8a16d455194c8876317941d88c470896190c30d444b8762311c2258c611d7a406a1d8c365089631849ce8c6f002217941b482970762309472f8ab28763184c0088365089631849ce8c6f07621c2c14b85e506fe125426a84eb0f661edc62a87550dca14cca72449586fe179451c444b8bca112c6378957184a125462386bb89ca1d74c2b4495802217941b48289198a397c4df8619064e14ca225c495188e1aec638844b261260e235dc0110e7e255c612828b0bca4c5c62a84df0c3636444df4495802217941b48385052e0eb41938f0918e214cc39440119826125462386bb18ea00446308ea90b2e3094b048c6e80231aec63a8c13002231cc1b7872e8d7712546238c1306f21aecc028c608d7712546238c1306c21aec9158c6e8d77304c00889a718e51256609801118e61aec3ba849518e91dd60088c7306d64c043858a0f18de1794c4a46bb9826004463985e518c2587c47a89bf0c325f942994011802223c46374011802231d406d94750d3a1d544688c6106c217943ba876d184a207462383770d765644986931d0f9a1c2c26a84df0b125b3462a481d8bca25341bd8c37103a14cc4ffc61913370d9c1568319308925360ff88d118c20d842f2899b18e227fc30d894d0c3127fe06a81ff10de0d844de89bf1252251447a9239119a57ec92395c7022a041c06280b90f9a1f3c3e8871304b23c840cc8c369337179418386d91336186c30c84d509be1624b728c54933721bc4de89bf128a23d491c82a5119a491c08a87cd064e0d9c16c401191a231842f28957184a23c4637899b188e27fc26f8c5506f2289cac891a5022a1c2c2c4801093ff0d84c31499b85222e54638844b137a48dca538f09186d255e2f2837f0ed62854a72894d89aa137c21448f18e360d8c27292ac91930c9451e473d86be525c91396da8e5355cc61b45f993fe60e22cbcbe52c3510a62c48428890f53141458e5f18e5112e2f585ff0c32186c2c4859709aa10a652e8c54876f057c63643b5852e5d3a1d8cc6d0bce17f47788a96867f1a8c394433b816a621a06ac0d506760ec443784290bca17f453889bf152e0cec1d88365085217941da83b710de17f44a48a2111021c2c19f85c711fa57ec05a894d022a162492387cd30ce29c44df861b09aa4b848088a5e867f10a42f283b7076a0cec1d8886f11e10cee21485e5076e0ed4464833b1336157c2fc8fe886772324214833b0c1e14742fe85f5089621d421485e5076e0ed430c8fe9137e0cd447a815115ae1fcc08a84870a96129c5d0433b88965f945f484290bca0edc1da873d177618647f489bd137e0cec19a833f127223d40a887f325b2045457848c9889610a4bf283b30b362fa21d9c6110abd0ec61ca844b08522fbc1d8859b0b1e255a1d8c4290bfa10a42f28619137e23d41db83b51fd20cd44e1897b07620ecc53f95f5300e2e644648b7692af255c5f1462f8c5e21b42be4a138c1a0d0c451958911211fbe306851d0bea21d444292a10fde0d0c44895871145121e22584290e16121c5098bdc933717d41d896e71e2214dc79a444b933610a42ff85e5076e0ed4ac089bf0c3613544388fe90b12166c2cc844b16e22a5c90b8b93179e29745078be2889710a42f283b7076a21c42ff8fe90b3256044df8cc70b12112c1be8abb0852179454088fd065e054c05a8151022a266c2ff83b7076a56044df861b09aa21c47f485892fca526454284290bca2a0447e832f02a60df42ff83b7076a56044df861b10e225245108b352f1a2c6255dcb671f0a2c52225c4290bca0edc1da88710bfe3fa42cc899b2b0226fc30d8949144228a444c844b15762db4bf2878b2b8e2dda55dc4290bca0edc1da9581137e331c560844b15762ea45c68aab8fda592a225cac1076e0ed42149581145217fc44b87f70bca21c47f4859913360e544a48a210f0e2aac3e692470896266c1db83b50852560451485ff112e1fdc2f288711fd216241938a50958310a42ff85e5076e0ed4ac08ab3937e2a5a555c4290bca0edc1da88710bfe3fa44cd8589064e21924cdc4290bfe17941db83b52b0226fc30d88711fd22aac663859b0b322d245aa8b3f0fda592c4cd8b42955710a41db83b52b02406a39ec4290bf617fc5dd4487885217941d883b50e161cf424346db8db61eda54fc5f502c62212542c7ed1e412a0621485e5076e0ed443885ff0b8d1ca695783fb00e6094a243caed0192587c24388f88d9b57fc2d286cd0e6a1ca453cc81f102a0262539c20d0ef929ae18c92c0929b0edc1da894c8e131db43844587ad021474308858704a5299e1bb963694af180cb884a4f8c1e0f140ae4a49848e29061aa820b04125222509c3b1076a17842788b732c3526961298aad00e602bc39580ee93471c6c77e48c9879a23224cdc4f3149d22763b8889c92ff))) (q (ReplayFast.packedGroup 6 0x26fc4e18929131623d447089f104b6133c26895fb119a03fc3ca81670d0e11ac03280bd022e022404389dd0d9523060088d35202226fc47a95fb110b02d43ad48558022139cb2e8dd701b6184498a88c5070a00446c988190fee21dcae88a2501c618dc6a18a8f1dda0a941a08cde84a3004427380db002259744f9838504a11ca622882e28683021c85680ff11822502128c367064e1cec8048b650f46094467f8729193909465128d1129fa323a0bfc6b70022094442a80d50bc61cbc1a088ed176e36647348e6d09fa62444de89bf138648dc47a9239123627c4afd88cd248e571c35680b5022a1f343e887cf0e161c34c4c8f210c66221445c817e91db139c06a85ff0bc61cbc1a083690c3626fc4e189c111c2246c4f888eb117a23b42cd9573123e3a2c02d8d632e6a327248fc9611bad23b67328e8b1b2921562f188551cda40441b289bf138623d491c891b2c7e57ec70988811a9202d4726870b052e5d8c12194c919ca05d471a80872e252156273885491a7166cab348558bc617fc30d89bf247223d442a8d95119a491c2cd9573022a1f347908d6284a3094400848558bc628fa1a0c34109fa350a128c4e7064e0d9c2f1838504a21cec80889bd137e270c91b88f52472534c48d95fb119a491cae382ad016a04543e6870b31325d9c0ba8855110a366464e8d63010e2bd43c481c8910b3a9c672881d1bb921566c98dd719be20760c9911884a30c9c1b385e304a22d941a0872f89f258e42ff8e688683352467f8e8b1a8509461b285e310de1cbc2ff95630c3633fc64789bf1386261c1bf808729a6238450a80ff054a09441a0472f9a923394394d63f017e354235bc0110e5221dc35b8e670e5e207473584fd3122270c4f889bf11ea0e1442a95691a8d2156103828925825a141928884903b004435b8e6709fa1844462931501b61d24675838506ce0c9c80487eb2de23314138886b19c6351c1298589017e047c476472f80221ca439786b71cce13f47359891138627c44df88f50b3655a46a380db0eaa4a443ca870b0d7e338c0c08325052642a2397d65d13e6376c6cb8011064e1cbc7768ce3010e5efc1ea9405012a502412946b78c220e1498194752a9a1adc3aa87f71b2e17f42738369052e17941d6881d1cd6166c30b89bd1e120c9449489391bb62ee4671481d870a4022394c011070a39bc40e8e6710aa365c73384fd1cde17fc3948369040e0a242f2861b138627c49608b75064e0c941208e6b110b39d4671485589fa0dfc2f29078903b207473785e505222e54735859b2ae629ac6ed481d9cde365c00887758bca28fa39dc29720111cbe35b801089f34444ab196ed2b862344ab384d509f21f343858e470b125b3471747299cce274c6a346bb855a534a35bcd97144a351a2e1d19b1f6243cc8ca44f78dca38921dbd12729661bbc334866d0cde44a489090d70e322152162c95b24965842159c63105650aae3b584d9297508ee1b8823a81cb0c9c3f694cd0759004627b839305562b9427b83b7188e0aac1c988770022170c2db8c7306be03941628c1281cb31cc27b83b7188e0aac00885b701c913de63a86050021085e1b68181055a085a1dbc15f055700442fe8c6c8023004463682ab076e31d41c98ae4876f0044636815f188e0d741db8c6f0eba5c42243c3792452540a1dbc2ab002231b4a628c1302be311c1ae83790be2182c4638c7101b2254cc029711117a31843aa85050e76584c44287ad0b121f3479f42ab98e621bc0088c6d0bd60d941db8c470556304c2438c7510ee0e4c162c2c518de13dc6129251249e30dc152921106ea253c4a88ce9310e251447a87190e1a028410288cd11a600c406544f78bd60ddc96d8bd929a225444aa870b0e321f3447a89f118c22334afd8115016a62647558bfd18aa13843609212858b0d942f5860b227e51d461287f706ee0b146388ce9310e1c2c05a8ead2ec631545fe859d0d862842162c60b0726228ca3a83651606194461b818b058a39dc42c87a327e1121e1bc848718de5daca6f44878556304c0088c6d09ee0364612895106da121a321c9511e3913de1b2876b2e210aae2f5801118da13dc63a80e581ca268c63740e581aa0e4c1b285eb10de182c531913f114630943aa837703fe4b6c5ec94d1129e254439087131252251447a825904ba1efc46695fb00ba039401881171166066415544f781aa004463685eb06f253e463788d118c20d94437860b14c6137c638873d01b2253c5e28ce917465c443e887cf0e26293408b8767123d137e2d79612876f00441db43038606043e087842980ea04d21d8c3272581004600883b118e610a463a84958bea2d32225c69d10ea4e94ae883092bfe0ab415c442980220ec463995f718c20dc443a85e5085231bcb0d89bd246e540c612820713161d7435d8e511dd6311c61b80dd198a0a241794429876231ccc248010876300442f283b118ea036c2148c25040e5824637921709ca26fc53488f50e1657ec05a836d2df625aa214c44b188e125421484d918c110a62258c47092a13541bb83650bca137c63784f708524c7226fc0110896311c24a873f09be3154321895125b5190e47a95fb016a532224ac37706ca1794986444b876231d400885e506d2112c61296090512397c35b8c6e889703541d88c7501b61d5443785e514c6) (q (ReplayFast.packedGroup 6 0x62646688b2d2c511f4e008835f14e2263c738837725b6253c4a889552456038c3b084e9125224e447a88e1144e097407f88cd160651d419e81370fa63722538ce4714ce364a535c5e70e32531c5ec875506e6228a000c8e50001298e2ce86bd1099293604497cc876b0da41da4a279cd239c4726498f9b2639c46c34933852e5aea472c15f02fd204627d88e4800305fc000881082830e3c0ae40018022289c70880010bde14140a08d730f7a3474b1f80bf11f22384499898f1be924ce04484e302011ef61c7873f06da081c14596251a9a54a432480cf0b0a5c3c75a41418b7a490c5148d1d11ea1cfcafd80b5299212cc6fa846309c622ea085c60b09bd00065138e110022380406a8e1311fa288c92387cd01823374388871f11ee23ac47c898511e6262c91b85eb168e21bc30284dd08ca3fac23584890a2a1ef44cf88a90782257449985ed0a86000408b810b0b1205049fd4a3f86da0a54b248181023a4d42513c60b002244fc6b980e311da38042828ead1bea02242718fcf20ca0f54a0482e291db038c46ec0c109ba2562326c5ef0c992046705801102fe23742748e711c022d1cb1c8d1d102202d406795fb19ba23cc47c88fd0e2a1c3491b88e113e2288c92388ed1c221d7451f927491db0044afd88f711d623e447096391a3a0e3c7388e0110ee23b4706970f0e56094c08f883b144d23b62f788ed0c9b140432648ed802228f46fa48118022382c0bf8e711c0217bc40885010b5a43f2408c17f1c1623745268e11002258e468e84e91ce238046fa806301122044706859d24a223b46d98837305a47ba408d6391a3a13a47388e01107e1d742f783650bd62d1c91d870b0e2a1c3453184b308c6175c40881150fda16bc97a481181aa18142f5886f119a5c34479923713162664728927508d61ef4b31881094c717ac1b2875d24761c2c03186292f361fb4b3c8fae94bf1aac430464d8b661932526c0112c7234741038e711c020db4aa5896b0e8a5bea476c62924ca628246ec0111c1639c47008d7311ba38441bf875f2c72347407184e90c0a537ca8b8b1f12b228b43858463016a238449688bf11da03fc5bc8e2709a128fe06a8a3d0f7604043ca80870d0648bcaf74a3d81125d6a46ece0b002235cc7388e0111ba383407184e90ec22394513cdf513a714044c748e581121af4472498f8b5a297246ece0b002235cc7388e010bde17ac58180db28ea36cc3aa869d2ba24e9407184e90e06281468e8959016a12cc2808df5011203fc46d88dd125223d412d88cd0326045465b87ed3131256690e95fa91db17bc25985011bea022407f88db11ba24a447a923904b623349238193022a1f34c4c8cb69183115c351969a912718a47ea472f8c52470235bc7230186287c5108985130e3be4246446b8ece224c34784c882ff05840bf846a89f35f5c4c785bc88d701c4008417f8d6e05fc235801111da5824397801109ce17f480884f9137e350cc3f88f51ce229a4c4b95fb119a255c38587cd016a0454460891f09811cbe00889dd0c22231498a80db0e9233acb0483850bfa40444e08367064e40243f588eb2de209c4435872f04a61624043965288d705fc35b801112b211aa397cc8f2222337a235c9d30e5e0a24235472f8e5e178c6a18d491a8a61fc27e98912ae626fc5198d1093a7274c476c28911d9277614483b093a71cbc2f183851a86352427e8e710bfe404469a8a69137e1c2c47a92392bf6233492380b5022a1f341b38327150a0b6c26082d91a220f6486c8351055e2bd414687551d6925660bf86b7052200445ca846a92af58fc7098d34929b35144688e4888d70e14273846a91db0da472f89bf202111ae1b3846b040e4b045ba8f6c88d7178c2fe9565202235246a2987f137e55ccc4b88f51a221f344ac88cc84a317fc469417f8d6e09440bf43418782022435e842c84a309441a08011202226fc47a92392bf6233470992472b8e02d408a87cd0e163c84235892f1b0d11ae06a8011202226fc91c92472b8e197438587cd11ea233408b81152bf602f405b80b51c2623b410a989908d61d843b287691cca2e9c9df87cf245911ae06a801101c640444e189f1137a262c27385fd099e118c234894d0f9e255c935846b033232aa4abc75b1c8d25363ad8e48928323d491c95fb119a491cae380b5022a1f34385892f89821d6c48fc3cd0b6a619a476c0110bfa139c51280e32022350c4de8e710ec229a44c5870b099e118c4604855864a2da21a0d4750fee184498187710eaa1e1c0088251070a0d9c36581fd06a2215410a82972d762a6c9b9832510721ee43e38341202226fc47a95c51c2608c455182c91b0e53242da92f4868323b427380d50b3654b43e8861d137a26fc4e0898b11ea48e445e8e132b8e602c2fe80e3099e134423486850e4a2784454816b153a0d0458e48ed99c2376427380e3010e24bc12b485586a20d9ca3a833f0c224c0c3b68877002202b4764821304a6002c058969f15360c6414c879d0f421e8cb7496a125c214ac29f845d1d3638946be953f1a511b2ea948a9488d7404407189bd1252096a128c5e304a2215406d8755070a402400884fd0c220d9491d870b1ce258e419388c5107e574438188c11dda11ac64e80871f620f544b993cb12da5d9a235c0d50bc613f41b2923b0e2a17f480880e3137a) (ReplayFast.packedGroup 6 0x34d2000c001002205fc0b284811cce04fc4728e0f06ba0e3c305913f1cde0de41ce895511c2042c7358205085238ca102c00111ca383c008817f02ca1204733913f1cde0de409f835d073a042c7358505024a376c302894f246e22643aa895511c2182c2d683cd0c7a03b4ab7807b192202d405f8205096118f61e6838f02ba5554097956f279625b4a4c4481800205fc0088165027e2394707863d01ba0d749158e6f04a6047c27484811cd60e7c4a8895512a623d44f888eb117a20ec71985ad079a140435296810eaa1de43ca86ab2d351a961e687f711821aac3cb88490e161f345e14481823e00044728e0f002205fc09f864d160651d471994bf1e9a02240ea82e309023f142068fda8c7b0d749158e6f0c1613a4aa487550c7a39ac4088e330a024194138916c8c7b193471980892d9105960bf860b0002365c31e8377002205941ae839d12aa238475697851c6505960008d970c7a0ddc09f817f0022399c07184e90ec224c41ae839d12a2255447a88e1308205440b28e33016a0454755463d8002239470742058e7e351a09fc00100222394707863b1c9503be38e902e81c30db436540d58a0216b4b66400182fe04fc07780d5000200440709659040910a60b28aa511dd081623a8ad11a920de406c894f12a248dc91c95c7248e197430294df113254343b18767277e1eec45340e18022596489f8d4309d203845818d45073e25444aa88f5247225ecae395fb119a491c4e9870b016a04543e68d290c7a1302070d13f1a862b441c7860b04960d7c4378d1106ea3c744a7895112aa254c47a923911c223acae395fb178a233438a870d016e02f44e981171a52059406e80e102ba22dc459811f1402081441d89450f7e1f5209fc0ef01aa00040bf8011027e10a41bc85eb244658dc69a44299c9a280c6a4413fa27e00444c796391ce234d2077c17f01aa03bc09f89d300c6494209fc0d501de1ef4000817f01aa03bc09f887306be00442148755250e5da44ce896b0d4926768708e6892d721cc1af839d12a248e492387cd12aa27c42d784e914be1e5248bd5c512a110a60bf80d501de000409f842910e70de41ba8ddc885305fc06a80ef0002081c21486a586be00441ce8951247223d41c783952bf6233492395c7016a04543e6870b0982274c1ec989900c6026c196970f0e562f02214c35f08520e7233ec65d098f1f544fe899e8853254491c88f5071e182cafd88cd248e571c08a87cd016a1c2c26085af07b24bd4290872b02ba10a4142420f90f24b8a09fd13f040e004433e813f06ea3e1c6eb8dd9073e13a44aa88e112f627c44e98dbd01121af42ce81650856131c3ca413f841e04fa31ec3c101121af448b420f840e3e1c2f58395050e19f4196835f00220e744a888f507221824107827102ba3d34a0d8bbf3081083e5ec870b041e0e4443b85ef040e5a04b55836d12be54a4b878a470d4a062431e467d87221824a39954910261d24675874507ae19f2077c0d5000200440bf80ef051644fc09f83790c76393209fc35f073a36444a840ef81aa00040778011144e0de4c1c9637129e5f6c72340ef8022081c0778375073e254447a973f1f0e3722077c5eb10ee081c10a835f10de0e74b1b8bd901de253c4a88b811c8e1c3449c88f506da3e1cbcd896b3082233472f8dc9054a5a0405b80bd022e0a1c4a287f719a204fc17540ef8bd60d7c1ce8bd912a21c2c47a836d03164104c2040d5800200440bf80d501de21ccb2c8cfe90e7004496d895511c217ac91289d301c6059469440ff8c12137a077c0d5000205fc07f8787042a11d41af860b01de2be44398d9906f2181426f8d952e222f1467487630ece1f443e787258e4a229e4f2899c90e703bc2f5873f0a0a00448a294750b121fdc0858d9514161f344e998171afa0b8c044887281df004407792db129e255491b88e113a6038c2de81651c6903be06d875528ea0cfc00883770e7e14143c382150bde11d496d894f12a2255449488f5247223842f59841119a491cae380b5016e02f408b865d096611bc071825b04ba05940b382030e4a278499688a7268a014c077905e82cb0224bc140ff81aa00040bf801106be03fc6c9922b1b320db40b289d31af905966c984e9011205946ca859d2d922a8424041658726364c2748b0301b651d46b187f72ba20dd4908971f2d92253c15280dd12724f7207fc0ff02ca1e042f5837725b62f64a6889510e161f3447a9841119a02d408a839531320a848bf495788da5a2a3e9c64528e903fe06d94752ba21ccc38285eb06ee0e5496d94d112a21f3447a9841119a02d408a836d31320a8412240d5800200440bf87d301fe255c47c88f5130a254406a8a672ce633fa06ad2db1b0d016e06a805a827f035409f4a3f81aa62e20ccc0d50331001e06a8006916f035445b48a781aa229a4cec0d5133926be06a89ae8c670354319499f81aa267a454c0d5115122ce06a88b29157035445540ff8bd600441af860b14fe361c1bb80e3073a53445ec89550f9a1c2c4708a3f19a2021c07f8ead09c6389253fc63b002129c6104877c8fa70004008817f0fa6263c53896391a6929c62f3871914062f641bb8cfe931f391c5018d428fa71f4c0088a710bd600441ca898f1ce24b6c1bb8e4912a22554a688bd911ea246c1b687cd0e16621c46680b5022a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22b200dc01b112260445d680b30c1e0e14a05815d1a265952228d31902aa2db4be08312846b2df4189401b9122604414b8bad0166006c3078385001a2de427384510756055c5d08235264e5f542d18582846b2db4189853d088a113c11a82330afd2e865df95351742166cbe34bbfa5ce0a0c43b8bbd88da402a523ca4721752de61c2860f02ba0eac0988a95019e2f02448d811052e139c309851108a30eac8ca41af9cb6384c74040b3975a06bca058bad035e60445bc801b01662b3478495352cfa4d34bce85a3112106bec088b79070a183c05995350036565c0ae8131175a06bc5de93cb209a026c159845308a22e14448c5e51742166c448902a977b60445bc801b0166184c588850b06d254d41c283ad2b2e183c0ae8131035e5f84551906f1742166c2d1917281f703ec47c4acd8c262de4273850b22d920a65568acd16b10bd6414883105e92eee5bc86130a1e22b6273916c91230304c1440b3803660441b480b32cfa2eb4456934d176e224434a88d52ea12246c0888ad1e1260441b4801b016622b4b3e934d02ae2edc3c0860f2f6a2b54448879b048a1ae4039957e96a717f4a6548918f0222445a94bb7870a183c1b488a1104a20ac5db86310eda4d440c58bb2915b02ccc088bad28160e14b3e83690c260a5c28784e705061bf4b8f83ab02ae4d3457888ac91231a7cabf47858dba02621d1c67105b902ce1d18695274602ccc088bb711221e141058385169b19241b492d291230da41c3876d2eea22421d1d5970166006cc088bad176e2eec56a8bbd01362d3486a83a30f36114412191030b050e8e1b497af01360e8c307815d2836010c2d18456977b02ccc088bb7177a1e6c5884bbdb0220e14307815d0262003430980b306d25ebc5dd8bb70c921edcb42850b04161ae43c281890d3e090c02485a308b92eeec0880b3176e184c306838711421dc43b68891104a18c43db96f70a152ede1b4878110ee0e1c1d68283041637825d9c38711212eb6c088b4f86d243da5a6cbe10d3e2d4a56ad27f0d3a4e22540d11b037a458a2bdc381041d0ace56a905881670accc0882970526006c30987810a1e139c43b860d070e4c64450815505063a0c31b870328aa0a4c1b4815d06ae0eac09885710af602cc1199433169e117cc0c91e2816702cc81b82468567604414b834d04160a0e3c095d1050506ae0d582b306ad0ad6144820706d22a02159c2b5035a0aca17ac2f516992e2643b8b88975343c42c14b07a74a2c1a5d3c96d209a0b6a5d0ccf50eea32825ccd4d319ed2e4e6788e1319a92e36acb978b149d2c5628e8b8d162a025a5c6c043007e1512583cb070efd2c56034806d29a907c60fc8b1503e1006ec0889dd00352c360ae877328c92a065bf8b0d0481006e2d28a8130220da4bd783273021003600d800d2f6a293a5c2d11f22f206f48744a35946a44925b9c81f19d61bc25b6d19f1f6206fc8964b4fa20a464c0de912295032dcc5a79811052e2c043c08b6d0da62a043f4d64b17ce1fa2540c61315012df61148ac096f3184cc088297169e2a062878a8096ef3ec4ac2919a96e76044149809b169e183c14b851d16da007cbf68b71a88e15f25b6c7ed10d51426284806e96d32b8c5a145c98b92174c25a4b678c6a3ff25b0d4170b051f661a882090fb12d76a40824296b70604b70926296b3055cbf64b579d624f225aac067261d2b4e1bf8ad296a71ed4842878496a342347e3813721812d3e1d59810969b5c7c04c4b49884a10647da496f8a3a16944b74b479c3a39c47114b458c1a55325a1c36d24b92cfe2e5964496772c6454a4b398fd61b644354b358d2e5c12599c4d915ed2cbe3fa9280953b1fd454e4b2d8d460db441a97050c8e0ac416e85490f0a06249cf842f0f6a08d43d64b298b36396a593c3752c6d132e2fe846509b2132a590c7552e712c7eb258ed92ca92c762d297ed14f3169440f8a7896330f6406784b0962b19bc3764b11a2da416407a8fa0961f03047024b0d808e4d3254aca95019a0092585c4e509b23192583c20b04892c160438cb295f757444514af9a07e2bb2396c3930e5a1ce44484af78b36319a579c31d169d2bc61a8963095db0ab418b4ae38e8a1ccc04c4a95952a009256ad69322d915feb96857e95a30fac36b845680df1e0403791ec9583000cbe7444388a2110c0284abbaaae1ffc79591aa9567474c21d8fd4954b1b4c36f809895270e3c5494581a33642ec09d8fb08a47148c2c04a83895a177252cca8314b12a86ac48be694f314743f48a79153b0f5c6da4a958d720932540c4e7232929fe09b908e94ef01b48254a5f8eea36a2525c7fd17710ba60c982e882ab53acaa0815485ef18742cd8e6c84fb0bdc107858504f9291e09b90889487021c6474a3d8526292a513c75d26ad28062c287b293fb14041e685ad08b127964f892a5153d27864dd8000885b13d435e859d2d46022451e8485085909ee087827a93a7038c74649cd8b36290a3a0c0db28ea1d044c7499d81b651d44c7c8130e9125ae3b0936291df1d0c398809891cb17f407188a78ec23baa439ce69296e375a424cf9f060d0c1618287c92e292046709929b14ed1d9e31c94368d4b219443589cd003d18f6385972c85d706641754481916626ba214c5e30c364a64a8f420591ea48d20b2cd450ffa344209fc0c1017e) (q (ReplayFast.packedGroup 6 0x26f491b85bd175a14240718fee97930aac2fe8a3f260626f43aa8bc8855717f451f82ab137e142447a859b035d2f264c58b52978f36b4a8f8d08978b291c7d84ac5a2ce2b1482947078e0e11ca5e1c7f5023a5c6a5ddc3ab06252e9e5d3861c8d9f1b3c3da4bb7ac3e305a306c4d9001a1834c0885e101ae2eec2ff861b137e260c5e08bb72cf655da5e0c5e10a252efe2d1902a97772eb480a83ab2031142660e85091e292ede06095ba975b03040648c1c975355946824ba7912a26f25c6cc1d17e2320a383c70706ad1836c08860d0abd2dce1ad835f1a790aae1bf82aa952f13ec8274a3f8bc22a5a030c061147d2d4e26c8b5296172dcc37a4af189ce3b5a560c4e716150b3e1678ac095530db457848f18bfa23c21c0c38115512e1e00689e096fb10d49c84b7980ce4f2a3acc2070eb129961c48a6496b30df47924b3b86ca2e1a599c6592049216e37e885a947f1a4451f4b2d8c925a12444c4191d71221e1bb83751ac11f2e0068c10832b1c241b7888902c6172c4438735032a219c3e54b0d86ba5c4256ac37706f2363a569c3651aca26fa53ac59b29c922261b7816311111c4627284d91c05031eafd95c7018e02ec388871f09011ae66048c230d7230ba51cc181065924d616e870b2c652246214951f0e461704a4347f19a4a23447044733b01a381c7118d230e5b17fc8ae46b98bfe10a2238c93508e10afe1b68204848f0afc123457f8f76131a29ec36f0fe2221a289c37f147111c638f89ae862f166c2ff8512862b355c38c8d5c85eb395c4f38e5c84fb0dd41bb8d6a846b587c60442118bfa10a20b7c4710421006eb2f8152801b006cc08800d07060a24103816f0e7e2d320b7c01b302200345a7873280376044006828906d20e0c1d68207003605bc1078b0d02660ad439c863104fa0bd40d68353062d05be006801b30220a241b48383075a081c11a9625169e54a40b78b0d0b0a055c56e93d314e908d6006801b03572e54c08401bb0220034309828900362f0a059c207035501be72f8c3e801b6044037829706d20e141d68f09064e003411a85a30a7a02cc0ab967d16b22ab42bf8315165a0fb435c93c0816760440378297046a168c8b99811070a2d3c037829706d20eb41938f09003608d429e953b089a179428485ff01661cfc5cb8b330e5902ce00d981100de0a5c1b48385075a0c9c11a853d0a1217fc307815d169e3c24098953b001a11342f28b4d01661ae459981890e5b186c56989bf2b8a30b229ec60f26061cb4b7b8a94846b60441c2800d00de0a5c784861306d20eb4193801b0c1e1794c2682350a7a018c448873f0a16609c8b64891acfa0da414b8f0902ae0eb4193851d169a1ae4039957f15aa1ecc2858891201514f611a967d00366044037829706d20e141d68327309a3c24307851d260622843968a95176e14f41eb87f50be6090c2a580b5022a17940a788f51dc908d600d981100de0a5c1b48385075a0c9cc26800d1e12184c5a7844d0c1e17940ae813116f208d426a98270e7e2cea5bcc29706d2183c981872d152a02ccbba850b0f6d2a06ae28c88846b613430e89c111d6057408f8a81046a2b4cb008c2b0ffa307a540cc5f306e301a40fd83118cd081691c82048a13166c64344518d3215f211ac37d16f906c61c2873a82ab5ec45d3406f975a08d4993801b30220da42288155263201bc2d181b102ae5f54bf641b1846a565c0aa406f8c261bd404d806e82ab006cc088bad264e184c954969902aa06c42d1869b00df3b5c288806f239e3f3c20891e688a34c9c2d292a927a25d3c411832100ea4b92226d539171908d611a981106d25ebc00d823516f2168c28e8bc51a560b34b2543a599da30ba141ca81220908d6309801b30220eac11a95f7178108d6c0883ab074a14245d68283046a168c37a809b16d908d62849811074a0a0c00d83ab175a08d404d940b103e14741868915089a11048ca8b0b1a5636d46898ba8846b2eb4c08845104690a0e00d8bad18022fd46018bbb180a13943b0859b10ee1834451929105061c643818bbe903f25cc0208013149d1fa61d5919a8a131424c088b010f02006c5bc881f0fd22f163098bc38a1e2c2c8b6450980362eb4c088b010f020eac1d286130b4a08d404d881f0fd22f0211ac01b175a2eecc0883690c260c4c5b682350cde1424b2a8bc18a1e2c2c8ca45098c263b5c28886f10d3214225dfd00b17f50816a6c8204971b565c7b28b8c903f0fac369881e977730045fa8c070bca13947454bb398022fd47458c0696fb0dfc60f4b798c263b5cbd6481f903e1aa2566cc8309e231aa00dc01b16fa1ef45664b0d89221dcc1c18289040e0da4a94863112ce5a12566d81100362de45be8cc50706081c1b4860f161a055c15a8739159a54a4318858507d62b74b5b957e961b0e0c2488b0d17692df6c08801b17762de4399cb7d02ae57dc66283830512081c1b48b4d172e1ccc3a2823f2bc62e869c9872a96fb33141c18491176a1a84a3295b096f3604400d8325198905be0b78add17925c8254ac76d176514f634e8ad5031620943b680988167183c1c2815d001a04c454a80cf2d0d006e00d981106d20e14059853d0e7e19241d6860f0a3a402c45688918be6124c24b824305963a1229ed81106d2006c1c283ad016614f42bfd64b059a595229ec6130a22) (ReplayFast.packedGroup 6 0x2d1406185e5063e3c24ab1848d9a760c5c687431f88d2142a0a7c5f52b261fba061c0c3063e053c560431f818603ecaa9800d063e184c061860f02c2157c214c0d70c26143c2468891085112362fe8a3f137e23d491c84710f82306a238cacf1c26305a214c5fd08521b9218fc0c3029f2d1407d40c3818617f4c2f8a3e821314544cc40c382122b0418f81090c2611c40a781612fca142406185e12ac6587c2e088f911ea26144df848d0c3a1c7441145098bfe558a0a7c471063e042430981612fca053a0aac1551f61053e006860f01f60e3c2f08509175a356cc4889bf1386270447a88e111d6053c08a8ac70a3a17d43f985471076168c6994509801a21d407d85e10a12240c4df88f5137a48dcafa832f29bd14266a9831704e63452238c31f0212178407d84710a123b8c6254509afca00342f0872d0a1111c643a800d182e303460e85ff0c3626f491b82731ca2302a139d59702660e041398f1a863f042400685e108e20c7c06186b72ac6587c2e085ff11f220bc73f431f801a04242388571063e1ccc4088d24863f03ec2d5831f120626f491b800d102235547288d16863f240c4de92370bfe183c0998321063e427c2a644719d9a11c42cb85ff175a1adc64445978852165c6404471983611c460e45718212184c00680d70ae222540619724912b132c448c59b1e2915c600680d70c2615c43f8c50f0f83030481345719d9a142460d84718bfe29a2084c4d913760034238810901f62e5400685fd0bc2186c4df88f52c3e15c4c3885088ae31f042b8859b1c2635623e0c5e118160c5c26544718c26058423880fa863f0c7c52a447185223c2219cc6ff0e9904262f0854f0e661fc42ff8465147e10a44de89bf157a342c91b898b11ea48e4ac08af506fa597c44b846b119a22043e08763021211c212cc35b300a0ce412c477387124d0a188c96d06211b3e3b986ce8167000c05948238b3639f2392c8f5137e6242372cd590b2e39ea366c37b0326600235cc525004918363918e7e8a2757ecb0f8d5c81cb233408a80e484b3587c06487a681f703ec006825919fa559461142598bca0962285c9bb18d10af609982bc88d32bdc63585ff13fe207a12cc0fb3022184c12c8ac10a1e144c2348b011cae1e043b091ec88d3604407d825908d2183c560851305562894307800d1a7a157c69f446981f60964560800d0a9e0a9c51280e30bfa186c4e189f111c226fc91c89bd131634e469d8ac90ec229343ca86ad14d2491c76284d10d6a56e438687cf12e226ba153c7cb11e2319212cc00d01f6604412c82a7160231ac5128d3e854f604407d8259054e183c00682ab144a34f469f83bb0ee20652155cc690abe31aa153c0fb001a0a9c2cd8af7144a34ea153d81101f60964153860f070a003407184e7074226f44df89c1131648e445e8a25055510b614c832503f10aae2fe87871a7634fc5649303152a625cae388a10eaa194c3e787f709a2133cc05868508d21c92153c86f0c1e1f2c63581ff06c617f49818a95263218643aa8653186a26f44df837b1252251447a9239055210b212cc0fb04b218343ba86cd18d1096607d86e5001a6044306850b0b12166435c82ab0eea0d8c0ff837f10e230d42de876b145228b449088f5247224b415482a730f60544591888104b200c405c865d0e260662372c7750f950aae41182aa8d73314cab28d268c1b142c3ba8af68a170dfc3b594e4885b0a9cc3d888101720314389819904b10aae1908a5081f7136430685e1302203ec216850b0556030c35b8da50e3a1ae46d48b01312a36b235cd891137e260cabb46b78bc22242155c50b085a00343069811185a0aac58086b88a1710b407d800d0c1a30246818e711a0d10b607d860d3022142c35b842d160216aca9f8bf11cfd16ae580800d1aae39c46ae442db022183407d86b7085a54fc372859b17e239ea216c6b7001a16ac6aa8d593122166c4e188e112f627c42168d3101ae03045df45ab8b5639c42cd8d528b5716ac30e46b78a16003435b8b0117191ade00686b70d722fc464046b9aa3e28844c3989109951ade0068c1b182e3064c4889bf24722b3a285c00d0bc217fc745861b137e48e4108956310223552108cc812a3e305a07dc00d0c1a1784c0880fb04221ae4580850b1b5a2f1c35b8d088d73183400680fb04221ae4372859b2e1636a2372c5e101fb03f430e46b99a0e17f451f85ab912a26fa108cc2d04223022285c60d001a03ec44782ab001a17fcab188111a0d0aae35c8c2c81f72e9c30682ab30222c042d58b210b12003430980d7175a409c28586e5144a1784c3885fd01c603ea5d3c60d055660445808775164300345e08c89042230722d5d81105562c04006861301ae2e9c5d6902b204e16ac28549c59816271461f489591ea384a2b8c5e11022345cab98d5885e3038c59042ab801a1834c08860f0ae20aac1788bc901c6166c265cc1911a23212178d1e31e0a45ca155c571001a035c30682f1055617f451f80e3137a225428442f18c3a26f44c582f101ba055c26583df15590bc6006861d137a48dc2de8bad05e214222b8c60f30220e142c4861d137a262c5e7930311421d542b8825301ba2d4a5e7c5890c1e0034c0885a30c3a035c309850b179e18744e188e1137e23d44de9237070a055c2de8bad0a123fdc5638e16979f))) (q (ReplayFast.packedGroup 6 0x270445e88eb137e48e447a89bd134224e44c5838706da0a5c39d96092d764c0c87b94750eaa1a743fb937310723d0c3dc857102520bbc0a285630ace059c02b85190d2615ec0638c048af7064c0df980b185515c661f8a45183e30f45fb88cd30162d4c08b86b301ce031a00cc06f10ee494400c9810845b0ab41c6831b045905de91c88f502ed06260c0887706da2b6c104838d055a5c7c0c581890c8a1df4b408af904a508b6a6b8163105a06a496e401980de0db418c893305e60e34061801928ea112c06d401980de0db418c89330bc2163c2fd8619137e0ab41c688770c22597456d87d91e120a4c116822905ae0b5429d854100321354a698c81190a301429ac9c1117a270c4f886bf24d65c5cc0545138d3a1b2a248c20d0ee501be03780c309222784279985f2c091246061806f00221784234c5fb0b1e327a1a3c4631fd10bde1a8834705b10bce0618010857b29c429a428f86460a3c0d29005001e51fc5399634835f587c606406fb02201bc0d742b58fee2992139c129104106be0618273035e2eb415a82bd198e26fc47a97e50a250af6bf28000856b2eb427982b51376144a15ac8f5137e331c17b41af84e613cc2f08b870bf6163c30b89bf138623d447081af0182384cab897e5064e33dc14987ed091906be2f08273170e163c27985fb0c2e270c47089bf11ea26f449c81af056a0af41b495f5065e0cc496c90f719610af61b490f719e906be0d785e104e62e1c2c784f30bf615c215ac087018204020d7c5e104e62e1c2c784f30bf6185c4df88f5137a24e41b481af169e0ad418c82ad1732021c2e142b5abea384c197833125b237c2139c5e10186004466389bf11ea48e4b0f8c1d04e6320c5678c89056a5f9464342b58186004466389c1117a23ac4de89390b1e0ad4620812910020bbc0a2980b00f606fc3558855180d0ad60618011198e09cc6418acd138627c41df8b4f17662ebca6d4273998e26fc4de8939052e0e1439d8c872a760da46448a811cbe08140c08c2f0632301c15e8c40827f2034a84406f937601bc09f858f0bfe178430c89bf04e613cc47a8ebd2c3e306a139c13f0bc217fc2c78619137a48dca4d806f018605942f085ff0b1e18644de9237293626fc47a95f51c2e2044ab1832f022a345ca6e8a8504e505962f08619137e271478a8a33183501be09f858f0bc20bcc03782b509e213cc66389bd246e526c61d83bf02c90ad609f806f05e611a42bd85ff0b1e178430a89bf130623d44de9237018257d419788990eaa124459b82b48af704fc179806f08d217fc2c785e10c2a26f491b949b137e23d42bd95f5065e53742d58e8b2fca35a22d5d7e51bcd15ee09f82f300de11a42ff858f0bc215c630a89bf11ea142470b44698bfe163c2f08615137a48dca4d898b137e15c41df8469187515c62ff858f0c2a26f491b949b137e23d42b881651d160c640e3832f29ba5f9461541c782a204543f98a7c82cb21d41b4838518525eecc28831915b631fc3fb942d147a1f9c29a886300ea5672037c2f3027e01bc27884f3038e3202037c13f0bfe163c2f08615137a48dca4d89bf05e60da40b285ab051201bc4ee857a8b5717842b888111bd23a2c6b5457198763a2c60f4165877e04fc17981650b1e15c42ff85e10c2a26fc47a8e170b2f045454245718bfe163c2f08615137e23d44de92370bfe57d4408832f29ba226473d875f1b5105961b483bf0bfe163c2f08615137a48dc4df816506421aec6408e8b185905964b0816485e71364a9d813f0bfe163c2f08615137a48dca4d89bf052e0da41c282f30ae2165c03745718bfe163c2f08615137a48dc2b885978e7615ee4de9237293626fc47a95f510220cbca6e8dec8ae3526c60f97bb0e7630f2179c3690ae2081c2bd82f30e7218c42c281ad15b90bce103829706d2259c15a82f32f5d15c609f82970bfe163c2f08615137e26f491b83b50ae223d4afa8811065e537452f457186d20c641028165985a5eec642413f8186184c00884f3170e035c09f90270a1e004448189c311c226fc47a8b87000213cc2b897e50bfe20dc819956302c915c600884f3170e00041b58b9b0202587c521448d83022d6c92a82da88d321c4232875d24ea13242ab8946863f1f345e642bd8252200421342ab9012131a153cd770b7a3882139c273198e26fc47a961f303628cc6ac4273929a39aa0e3cad3198d03f64a7961081f70de41ba8dd28187604407e8b0101f6003418f80c3038e31ac72b8d3f09fa1794b1c955b017e397447c836b11c25bc4ab88cda838f03f418f80c3038e2b042ff82730bca186c4de9237001a558c5798e511a1d09ce3e589632fca31a20e3c31f0186003469c956518c903f607d80c3063e09cc15e800d0c26179415384fd01fa143c98c85fd242e270c4e0891b11d622f4ab184fd1a76343c0e38c8d051a0c948a141c78b361afc043980b038e0b9c0a242a78c1e0a9c15542bd801a17f42a64273863e030c13985e50ae217fc27e861b137a48dc00692750fee558c15e848c84e7030c07d8af7111e1794234881f18d221d413945718bfe00342a6cc651ca6234c69c450ba532279a284c1150fe63c8218fc0fb172a03ec2848b450186139c2f2831e8a1314245ca80fa8a1303ec5a2850901fb00340618d3f18d62ca42f280fc8a1317fc07d8291001a) (q (ReplayFast.packedGroup 6 0xe7c4df88f50bca0c7c1dd887706de2b6c15681af1a360d840a8811515ae1fcc38097570e9906be1dd831f1c0659747028611071a06bc65a87110a690eee43b836f15b60eec18c94750e0a20b432281630a7a19d4b70431f8e12036ca3a86450ee21cd454f423187ca0f9c24040e5b022179400280190186000417989bf06ce0ab418c88f529a613641b382ad071a08d4b8f87f50fa500162348019018639340028e0901ca395c2c78a6118d5001600280c3003211a472682311ba604a42c785fb0bca331c4df89c1070a23d447588bd18d62084ab38cdb1a7e0c9451e82931cb60bd618f848c800b030c00c84691c9a08c46e980e51cba178c17989bf24720bd469f89c111d623d44de89390252163c72b8b9d248e2334afd95c70f9a045408c80b50e161c54386989916fe336c6c78273084e2004403880f000908c60728231018600642348e4d1cba178c1e544cb8b1e17fc1be880d027e16e4b014469937611a2118c38506d621d418c82ad15b62b5c3f9870105ae08c492044698bca030c00c80e500020bcc4de92372936272446189bf0b1e11a427984cb1b6217e46e644f3873e381a265d23909963a9c4f385f91ae2346c156925106da000c0bb44cb93f6380a234c0c30032039400082f3137a48dca4d89bf247223d42348dd11b9a57ec4ad95c71d4e02d4687870b16fe3582234c01901ca030c00082f3137e23d44de92370796395426c8ea7077e36321e5c99b05e504fea4d8129027d03962f280c3003203944dd835d08d20f2a245c7ed05790f2e5c08e4d1c9617fc1bc89cd0796372478e90032e2233a44a7865d0df248dcc3288051016131a1e5c9cd1c921fb41bc82bd1a6a03f491b98650fee3c342c4859909ee27e2072c5e51376122c17989bf247223d44de9237079600640728e091c0e526c9238db10f9a0af426540e5870a1cec1b382f3137e23d44de923709b20cd4afd84f129360392278cc35017e343a26ccd3d2ab631a21e5c019091626ec17989bd137e48dc47a9239079638247028e072f7657ecae38d71016a1c2c6a684cb9a3658fc622442d859e083401243cb85e6270445e88eb137e48e447a89bd127248dc2c783cb1cb639744669247022a1f347908dd3025220040a282ef109a01ec0c881bf0d5610b4c1443cba47223d4a4d84cb29ba5eec197815102a6045405a83cb1ba236341df909b18d10f2e1e592470e161f347908d611a9a343cb1f8c3489970d9c72c89611b9d122e00c80c31c9a380406180190c26122c72497e502fd122e2ff859b2ae618646e489bf055a0c641b394d31376392a072c0e5052e34fcb1f8c6a866b0c7435d421381b61db4b049475072621dc3e187c91e860d5c109968d066911c61b48932857b0db41c5831d055a540465682d72e3e5c74167855b05790cce3be8a9285e717ec6c441af86e206ba116c39304f6094a0d7c2ad2e3e08b2037c36d15b50066c47981100de00640d782f30666035c27986130fe10cce27980d7072603048138f0520110bcec08806f0c22157c0378611035e0e4c06182f30666582498187710eda51d41b384298d9602b60568213066b5a7c1294333835e0064279842885e701bc00c8611035e0bcc43b8333066a0e0438283b304ce3c221d9d5d10efe1a8401143358b1e184427988772c121db4a3a864506ce2a6c18c8381055a32e4782821323c602c4295433381b601ba179c0c30abe00020d7d81100de0ecc03781af0032184cb04850f0bc22e1c2c784f30bf6185c4e088eb138623844df898311ea18441c98289040e030470b8ac7198a2cb45ba9833028a1c2c88280871762122a174c36908e106be00c8613035e143c5c3858f09e601bc30882e9118a478c42c919485d32e1c17483350b1e17ec23285e11fd2146428b8331065e0ccc1b484f30c2e26fc47a89bd1272385c709811505e636a496c8d6b08e30624225c31903ad0bce2f0858f09e617ec30b89bf130603044db95770cbe23d470b81191c2611944e188e1137a262c4e488e524f2038c5e987650ed20404458863300fa22da174c5e1170e163c27985fb20ae185a11ac36903120c64a1741af86d2178400c8b870b1e13cc2fd8617138223ac4de898b00de18440618297260624cc3aa8b1b02cb51d4129811f06025a7c7a6814501a65dc200cc0190186059400885e10bf6163c30c89bf11ea06ba0b2c0191376178403782f30b1e17ec30c89bd1316184411a930302ca1364a3a87550eda132c2328f1509920c1c19383e1167216c460742358bc218644df923911ea2edc2788f1508e2306a0b2c5e10b1e17ec30c89c1117a23ac4df923911ea26f449c898b0c221e1cb04930309b251d411a875508ca3c540b287f716a6132460d812905de5bacc0580e707ca0f84ae3871f028a064c08c817a818f0dec17440198032031cc08428386da21dc3f395ff0fc61cc459e40c780de0e1c1b688770bc2030c30980110bf6163c30c89bf2472031c2258207051233144ee974d2f362dd45969529047e0c942878ac1175623544778eb10b562594141444b818601bc06383870ae20eec22594748ae3030c03780c70bc200442c785fb0c32270445e88eb137e48e44de893906da15c409490f728ea16ac3fb82ef028a15ec0df832703aa467a2d5cc05159e30022b8cc3f159e30ea063c6110bc200442c785fb0c32) (ReplayFast.packedGroup 6 0x502cb50429d8032184c30888c501b60e4c8048e83064e0d9c43b873b2ba20a74382870306ae0abc3f6875b05be61b49af83a88e770e4c80480db0c22231440c9315064e0d9c5b28f05309e1adcc36904907511cc61c980db28ea574434e820b0d9517f64008c408b1b163439845998ff6203461e45358c1e1cec43d8bbc899f17cc6ba83cd2992175c29a854a868f176c4914155a47223d41b295fb119a220405a81150e162cc2063d88f137600141a384cf018e1dac2de8a29145a28bc496898706fe17943098a7505e653945c3817f0b32183c2fe8af302aa2aac6214155870a0d9c1938b6502aa30fc60d86cd1809055691c88f506ca21fc46687cd027a05522fecc85163e6132063c5fd0bca184c6448c51070a0d9c2f98775190e0c9c5b28c07018e0bcc30c817f0b322aac62f40c7991226f44df8939066a2ceca698c4100020a9409480c68eeb17f41b285e50b3618644de89bf134223d491c95fb119a220443f80b5022a1c2c3e694c909823c8462f8c4106f61dd45c383e129691dd61b3836510de30740ff8921054a534c0bb832521b1133e1a384cf06fe1dac2de8a2f130e17943098a7505e6485c50a817f18fe2aac76b44cf8bfa17943098c8919063144437836511e21d842729217255a30744de89bf0e162e1c4c5893911ea48e42c795fb119a21fc05a81150f9a1d6cc4c8f2108c6301c6208fe9099204a42ab8426868f179451284e701c61dd41d089bf138623d491c88e1099e0d1c3e4873f03625ac4a578cc08f9317946ae8d2506ca57ec466888110fe0e141b38327016a045438587cd16ca2cc21a3c4cf0bca0e844df88f5137a24a43ba80e3144a0d1c30981610e7e2e1c0068385052e2d3c7848b4d03fa146c67b82571be1146e2c786132bf602d4a6483e38b6a45ca1a3c5e50742270c4bd89bf247223d42fe86131aba2ba46ad886f06ca57ec466888110fe166c05a80bd016e045408b870b0f9a1f3ca6484c100c634cc1e0980707c20f8c0bf88b70c1e402c28d8346899f184c2f283a1138223ac4e188e1137e48e447a89bd13161dd407184e7144a17f43e58b870b1e1f243b0955f099e4a4405a97c88f9717946ae8d5706ca2564466888110fe293405a81150e161f3469983cd09811f2670e8c831aae39fc1b295fb119a21fc44080b5022a1f343858f21313237ac1398cf28f830f641eb897e8f730f848e947738e1251d23b4cda72936359a3b2d3930236044497a407d913e01f23abc12b27251d363b08e7e84130824126473b8c1e1fb42d28b1d0a3a2aac53c8b7110c11cd608a80b531311cceab28d06806b0d441b694d3006a060465147318ff6580a396c4cb1bd91c7e6ae956919111c463f695a68e1320b441381710d6d1c068bc97f11f411bee9d2863525151b960df903a8d7711b4b9146b789624b841eb89748cbf1a8432f46b3868a50fa136c26d13e91a863508b4907951a86209841f08423ee2349d19d1f5a06fc89446659f9251142068fbe8cbf62047e34617809a0f7227bc5e713450c36877919f061a07040d9806b1f61008683f802120e204ec7b3438789ee41ea0cac387073d01f618f836f01b606543b8807c8c2b22a44fb87d68bf3568c3eb402386320ab4c1786ef1eee1a5c01145e1941221322e1c5912939170628e8b888b571afc82d457ba98228b22b8c6050ed621c491b89292b3225120b1c46d02c515ae25884b307b215662378024832b22740ca454d89b653c229ec2a52d95053e28e814e88cf119c3ab870f04061bea0b4c16902d6251227bc75f09ed134e2ac84d28a6b0454a54451991462284a36869d2ba220e42b5958889ef28b44968a2b127a292a279c5ed0a8d13661b28b6e891b1914b0a419f8bce067a240c5e90e3a0324b0f948f1e7911a632288a487cf0ab416e43cba36a477c20d8fc887771dcc19643a3b07a2e9475f43878d7e3cca17ac4610d321162109d26905a106be5ae83510745067e1bb8e3082cb1b6404c40e5ab1a109a03ed475042620e202cc427127e1b3200cc9bb3022184c061817f0b1e039400280190bca0bcc4df89c111ea23ac45e81af00b231a413984d919b23bb4192829305ea396202cc613018605fc00c800501ca06bc09485fb0b1e179417989bd1342184403e88c50fee158c28b8567070e402406d8327107e270447589bf247224e41b395c7248e534c32e87d5054a27dc3c187f7028a42ec0ea82ef05da01ec02c93f716da1a4c1bd819e80fb00640728613018605fc0d781650bca0bcc4df9239248e1f34ae3865d0e1623d44668117022a57ec01880b50252270445e88eb137a24e42c785fb028a0eecc4c92191d9a153440087cf3016559c05b807d0e1a0bbc3438ac909010eee2c785e505e627044758129028a26fc91c92472b8e197447a88cd022e57ec01888bd137a24e41dd8273016e01f45c98cd7153222dc38688010f9e602c319868705dd0eee6338c6517f6200478741658c26030c0bf85e505e626fc00c800501ca06bc09489c1117a23ac4de89390c220d9c1c3858f2c124c0c3b894750d961fdc1a894d3064a0eac0a282ef2162055c0b2857b17f506be2f282f3137e48e447a858f0bf6374461a95672bf62334ae392471a1e02d408a870b0f9a2dfcc4c8d611952021c27380e31d8905f6332817c81cb001400c80c301ca278466389c91186)))) (q (q (ReplayFast.packedGroup 6 0x2784c0880050742015407580ed02362bc4179809b000a3f3c0ab939321861cac08e8a7e874b14742f98b8908da1f0202ac3a10c1e11d4c088367000a0e3c30995b1015a0bcc031809b0dea2bc48058fcf23ce41942378055149e009c11983d9228e15bc52c91bb23de473c32c83c70d1e4dfa1d0c0050c260e8407580ed0a22046e2d196550466046a1d0d81106ce00143098511015b14741c795b1025a04c430785a3015a592c1198a9d267e1f8404c86611d1d0d1e2378a4e8237046c012434189ca30ea179c36711910b7e743972285830f34126931b096211b43b397230e964c2c31a8669023a046c40b877d2ec1094648781a2849b083412642338a3a27aa0e3c4e5190655946ab417f8c7218d441e40c7a1620eac85d400d801a0002056d6550582592a02dd431013100d61b39266801b283c00c4005b02200d406380ad000a016c79483670c26071c6178c29185a178c1198c09001a05fc17984cb137e0cd460f42339e5230b42f189e706c62884910898702a20bcc08a82058e2200420e3c05b1e520c9c1b381c7001a2e1c2c78341137a26fc4e189c1246e23d491c897b11d608cc1028335119a57ecae3924705261da408a80b50e161f341a3963d0982132c6af83c1152e3262119cdad0996122c6b541c78c2608cc2c7817f15e617940e383a08467179411989bf11ea55a46838335038d08ce30e861909fa17fc6d341c7937a26fc91b88f52ad234246818e5119f102b600c9811006a031c309805b160218442fb817f0b1e17ec46288190fee4c0c6ce80ad1852307c6168cc7025226f44df89a1247217cc2b189e70a2a3024550877e815b184c02d8b010c2217dc0bf858f118a20641c2832706ce0eb49818d9d13e64c5443b8341137e23d40568eed15c60c243bf835108da2d0c16f875b016a08ccafd8313194502b6309805b160218442fb817f0b1e0d044df88f5118a206498187330df61dfcafd846d1109016e0568005015a0d9c12883b3038e2e1c02d85e5198e0e944df82ad0632534cafb8c2c80b72e1c1d98367068226fc02d8dab099635a4156831929a657dc6d4405b938222f447589c313e2246c47089bd246e26fc5c383672bee2d3c1fa82ad0632534c6d68da5194613f402d43f58ed213f41a384cb00b632621a3cd6d04e632920e3c1c7068d0ece2cd858f1b290d1e1288367181200442f28cc706c20e944df82ad063223d4a6981510a1230b20e3c25106ce0d044de89bf246e23d41a385e52ad234243ba8cff055a0c64a6e94d3065e071c6834347aad234121a0c61d09fa331c6c94297868e402a128c9bb04a102b600c86110c2617dc128817f015a0a5c2c785fb0c2217dc43b8367070a184c6d48cc7137a27044d088eb117a0d046b582ad046a5c7c3fa83b311150d062f9852b2dd62f3428a81150f9a152c2ee40ad8c2605fc0568c29185630b460485e50a166222056c61302fe02b414bc5e305e625044df4251801a0a5c1288c29185a23c46044251815a139c1284297801a166c14b42518c3a26fc4e188f5247225ecab495fb119a571c9238d051a0602d408a870b0f9a2c7c260834119f502b66d28da90e4a341a01ac035018e6044309801904a20d9c03e861126061dc4a3a839307ea05fc365858f015a1cfc2388b4f06324dcc41c87c70852328c6168d6b04e64bc466344298032184c2f182f3099e26fa056c61126061db43b980ac87eb00342144297975230aa128c65103621cdc39d4035818e60440028613141e0fd4128817f0bf6146c6168dad1b52163c2658d6b0632179466395670b1a26fc4e08d07065e23d4475873f052e054c0a88649016a04541c094c92ec600d42da809b1daa208228dc5e30c26283c128817f07ea0bcc4df88f50f921cfc14b851a8f93178c17989bf247223d42c785fb119a491c08a87cd1e420e94ab3877484a3283c1fa860f001a1f246168dad1b52094468347c98bc6003458f806320165b0c1c083a52aca1dd66848d0519da33e21d2cc2b074a307a1fac613141e14d40bf838506ce2d940d883f50bc60c9c17989bf2472491c3e6815487eb1ccc61641a983520fd2398c60f20151c9627e87252ad118f64008e908a97175c2a5452b825220042b143a9830e607a14ed5fb2b8e02d431e40c7818e60441d4800d053a0d9c06d94750e621a743fb807d08e20c649b988390f8e14ac006831906ce43dc5c380190e7e1dd22a5c5f3123e152a3bac5e50c260bcc4de89bf1272133c61f97871809133e47a85f306ca136426785b48a57031cc0883a9001a0a741b38731052e00645c3800d0b1e184c8b985b50a0622b21d4c3a9003110a6a3a80db0eda219c39b869d06ce18441c988770f9214ac1d643a9a8ea184414e887701b610a41d495d10e06402c15c4429a8ea036c308829d06ce0e4c43b876d08521dce06d887707023c247648f050ee510a621488670eea5ebc3e4c5f3201614743fa83d72d864f042a546db8a061b6a3bac367053a51d406d876d08521a7430883ab1d0614ae782852a88531a741c984288a5721dc805882510ce11bc35b87f52a2603421d4c3b30e0a0e0214ec01901b61844462829d03625744381863710320e4c43b830906a20d9c87b90091d0657fc6ce89f3064e2c045a182df0c2605fc2c787ed0eb6427416d852b0a7e21ac51a801f07fa44345d891c085bf) (q (ReplayFast.packedGroup 6 0xb7c0d680b30c62090218acc3f203e30d20d3c36d0302069c5719466862305cc65a43078412029cbdb426584ca0d2a182c5a5201621942368a7885e7030468d42eb8bfa321a0fdc7770e8e212443241f3a0c641842a8905c82cb5824b2e89f30ca21b64308931501b61db4a3a869d05320cac5cf81fb03f207cc0b2872910d221ac33c830685bf0a2c94442d787a65a6a0b2c7b30f6e1db40b242c1867e51d215dc7710f690a762e284c885030f848af427f8b2a14aa13dc6010b8504fe301813e84cb62c413242778b121a82104c0cd041109b641f83b684d70dec17542698c5e4a82132c3510609095e302846a849b1d744ed417d90f21f1201bc03702f908b6872917084571c6c72e41c78192302a084c10909b106ae5d68c6a831b1dac3ae8c2882ff37e47288dae82ef1ff4426417181c6095a0aac3151a7d050e29384a6821f1f740a140ad9c12526c6d8409d818213c202dc3610f4e61ea00cc3910e92099ca94400d8e323cf2002c005001a00644ee981080ab16c4b204019803200140d5800c804760f41d18ba5154e29b200cc0190c2605840e389bb001a1fb4002861306ce0c9c146984f02ee1cac0c680010bf6008c30888c5262a094c13696a101b60cfc04e87490bca01541eb8f9f19d6186c52c85b1137e05546664023800a0034309832702ee06343f681c7051a0d9cc2781711376016c15880ad004618dc1eb817f2da25ff4552955880470d44395838f00461d6c3a5928b0c7e0a1441e886310ca16c4ae040ad815a0002011c3510e560e3c2e9846d152602640878023050a442c431405badba016c0bf96d0838f184c0b0800d07620012056c0b5015a331a0c6c7ed071e183c2d28aab0eca018c3958347201505de3f683d9136a0474a8985b10a224c2a0b8c367071e0ab4a8a8f2105ae32b4216415b86de5cf20a1c7eb0e92036a09ad1e32186154c8e7412b88164742061c5cb29ed016ec1796dc80ab139476d40238da6524434d8284801b0014011800d0c260a440b040518fea0aec49b400d8032003400280232c12184c0b08f090a9e20dc00286130b1e60741f185030d9e05c436d8a0080470064309802302c20144006858f0fd1008e3098161000a0e3c028802304ca0d9ca94828d051226ec13880db04d600340ab83ab27263c6c3958bc300aa04ac8ca40558a9e20dc30985b509aa113c21b80550d521c2c02d40238046006204ecb6d222a0c4a011c051001a153c002838f0c26008c06d947504ce1de4365836702c1008e002861300460bcc0b0402380a20034002838f0c26008c0ae85d30baa02740b082ad06ce09a478d409d800a184c0b082891376163c04e80b5018604ae0e384e709960d02061c61d015b050c4df409d8c261d6c385805509aa4c6c57840558b1e18744df92392b8e163c30e89c313e226fc47a89bd246e1c7ca4d872d195e536c6f4402380aa04bc1568051001a00141c7861302c20d9c14483ab0046163c188809d1b4208ac167838105ae14ec79b409d871e0ab499f812b025e17cc4dd824d0efa04745e181d70e96000c2b5826909aa2db404e4055801a014430981610756163c8cd800d0a9e184c0b0836700a2001414483ab309e04d403a8afd1e9a5a7c068940513760e3c2c485b505821354227861d16da26f44df85e500aa48dc47a835101860a14aad875501590146002805105e6604208dc6d70dc60262028d811001a153c002838f06ce01440ad811b260651d413b87790d95046e1b38005071e01440ab83ad0236081c5968b97047e001400c80cf1741046e4dd8367000a0e3c028815701da0eb478493930e56003408d81c709ce132c61f8c0b11e230ea08dc019001a163c08e93930a9e20dc00286130c3a08b44df811b016a050e13d827e823716d41ec85f3023a046c22184af0ad61aec985411b823a0e3c16582b7031a24bc99f874a80a30d9c002838f075a3c24006854f00a221dc308930328ea094c08d87790fee5aac08f8f4d2f364dcc0c782dd022a163c0a185fb11ce23ac4d089c10ac616e430c4051803200141c78367075a01441038b2d0e8a54a4140405193760d9c002838f075a3c24006805102ba174c0bb84d515e2071c273931b2de6132c05a870b19ba30fa0bbc58f000a184c30e89c111d605dc03d809b1a02051c98d875b022a0b7c87d41778b1e18744df923902ee61b4a46820d01a20474483427f91ea17941d0427b937e23d44de92370bca556cafd8d17293635720bbc6132fc21d6c2f2870b2b8e09fa028c5fb0a9e001408f94052d3e3d3402880d12fc214cc2f28619137e27044758143022a05dc6428c3f19da32220bbc17721b209ea13fcc85187e0c5c644427b8be648e447a829d304205da116d1ff2126478c863855d0a2204dc559411b86a20ab411640c397ee526c60340ad992626e464b409d9d6e0156a698c0511ea0eca028c35104f50036c088055001a6044002805505220d9c1c7860f018617cc70a82f31e1202b407580ed02ae046c9c9809b0e56047411983d925461fd43f082bb0596161499f8051013202743da890927e655fa04ec291071e125c2528529013a0d54bd940ad8be6183c1c795b1015a04c404d948d06aa08348058a4f023a0f6495187f50fc20b2c2c2805104fe125c97687b4876755a4a698c94874357ecc3d8c1a80ab015406189e080ab) (ReplayFast.packedGroup 6 0x28e417b4281ac2e395ca3a80db0d3a0f2c1c9860910ee047c094815d1b9a0a041568308850302e41ca8d3901ae5494b95427b858e2542108c609069a081c1058afb28e5042628c864528e5041e2f5886f129e04244a840c586f2551a05cc0b91376320205cc56112a248e447a894f246e09ec29d8c4b06be21f44378a6f0ad6305c1088c652bf6233492395c7018a02e410d81150cba1c4c083828119060de43028921112e22643df8689098d0a0613d8c7f0a76139c546833f0c9a0b04008975918b20a8c1404107929e48dc4a8827b18fe14ec625835f10de139c614829f06ee16f44908c83020e1efc58189f31876066488f456b8ac2254413d8c7f06da15ac19a8c3a8ad714ec625837506da15844a8923911ea253c91b827b18fe139c3058ce91bc657ec466870b0f9a02d408a8f172c52062c2f68bd50022526c6418393067e228445182a110322c1a2b0c27b18fe14ec62584e70ac2320c5818f1d1875158629d9839189509ee29d8c4b09ce163461d827b00224c64163901b190509ee29d8c4b2c2e320cb8c858d187614ec6259617190615ac3e6887d0ac2254447a9239119a571c08a827b0ade3b322b0c53b073e312a13dc4e704f6049c09185950b1a30ec29d8c4b2c2e320c2b587cf0fa21f342f58a6f022a04642b78c17073e25444a988f5247222f4c2095c7109a02d405c87131d5622cc62c86b1135d09ee2ca858d187614ec6259617190615ac3e68e61022a15bc60b88d118ca1584273860104f6158c62c85150b5a34aa2c6c4e70a76312c2f5835f06ea4844801894f12a2254c3e889a111ea0b1c47588cd002204642ca8801025228440a297c30d0e015c0df827b02f515be43b8189302a01ba2b5c53b2c8e312a2adc5f116d5152e3f6923c8a77057c2734529822a398228dd3ab04a601de9f3807728425a0223dc33d066211ec12e41a986360ab41c5836d057a5c7cb8e87dd0ab606a4547449da2fa5fe48bc442d8e3639621c1d307271e2f4218bc5b30a0222ba155c2ab0c860aac1469239203e23d44f0835f062e51d43fb88cd248e04a4be181150f9a07540c885af0a9221ac19493df191a43645c2431785563c744a892392b8e0aac14689e10c9a3c744a89239248e25544f8886f06be0dd44a78169127251d43fb80db0eaa20fc38a870d062e303c274812905de1e541c0c2ed0d0e0aa4263431793c20b042c985af0f710aae1c088c7055635746a3828d06ba0c5c6838c1b1606345c07187610ede34f43268d311cc6264446196da862f0e044638d4706ba2c0c68b96db183618041a087f71606345c4a78951134223d4b9f8d3d0c9a34c42c9949e85570aac1c088c706ba223c18b438180e211aa155c337051b350c146842d0702347c5818d57118e355456f883f06be0de43018ce92e22378c1558dca8703057c216428d885a0a340af8d1e851b0a3447a895124223452146c42d051a231c6aa428d919a045468a8d43051a34e43f6963d1a5a305c0948593306623ac1b5c95324210a367098bb685131fdc111c5a110a50066038828d0a520dac1c083b70756088c1b382db08520a2414884e7021e0fd435f80db28ea0064878867123390e0611183ab05b60d9c0eb84290522139c3f6888f07ea001435f91a9166a467a1b5c115051226ec2844289851211ac14884e70e16146c38d83e306d64c02111c3ab044508ae385846b09ce146c38d83e306d62232111c38300e20f8c14884e7051211ac11590d9000605d438d83632b8e285c50f9237124e088c11097a1016a07f426883810962172427e84d5141a1d547289549076d0e0e038817506ce08ac14884e7051211ac98094e309a108aeaee8291051226eca99800928f219d4001824f0456055c5e2422b87061d9c115849d050a0e044b24533a4b2571a295c4f521cd0a36146815f0a5301c4278422b8c6a52e20aac1550a521c7411545298c1a395a28dcecd2a861344235871d09cd0b561a9800305a9142e27383e30e321342284cedd0515140e38c8edc868b0d14ba341d38d4e074a155c6f90f7619741554005800a3b4227fc005314913f60028c3889e3001461344e7800a31da272c005189113460028c62899f001427f44cb800a167a252c0051b7d125e0028df688d7001460a4443800a34da216c0051a9510a60028bfe87eb001463c43e3800a31ea1e5c0051c9d0ede0028c7c8767001471c43a9800a38da1acc00518ad0a1e1b08b8284cb284c37f8eca8493099497742418182381a0f0c5ad0a910696b4d83ed08ad060e03396b881d703ac3be40a7850e029c1039262814f0db405340b386f20922053c759014e0a1c10381830166090402380d281671ce40594183850e5e643ac81a5040e029c7589795269a572c0f08183282219a40fa41878fea0ab418d818707520b6c1ac8b5e876347ec75791fe875b20acbae43a390f221ec04c438983aa51d21aac13d0ac50d2e05f80c119190d1e09d90b0867f0cfc1a0c39128e50cfe4c7954a86570d0c87c43179aaa48ac6ae42778cbe09dc18b83cb082e46f218bc42330950bae7c8914301ee401a16fd7df10fd0a2e0028a8880e3001403842638b320baa12dc71b0e32346a107c6010ec2038c274896b114e1e4c12d926b0f2a5d0c26886ad0caa1c9c03289e927f1003e00782628167081c1c4820f0b0a0a2c1038389041e))) (q (ReplayFast.packedGroup 6 0x2d4bd783250596036c86c824f09810886bcd82b71989081630888770b360e141fa84f1040a085417484fd13e608840c0818b08525f2c35f819304da0eac88e422187ea0ba427e83670c220e1411080110b2a2004a9687cd05b60b74c0a83ab165a0ac4a3a96ab0971088617489f309fa13c41b38611070a1724bf48367070a5c7cb45420589e20d94437836708d607fc4ad871b11a2285c50e8a1f09a224e445e8927044205d410284fd06f608d44a28011054a0a5a11acbcd0a7a4b62102c367089507e61f180590322166c1fa8509119a5c34385871b0a1623dc3e6846b11d622f411a84fd2dd6004458f830706b214445318b190fee25da0c8c19109fa0edc302859b055a0d9c18c81f92a0628a44dd94d307c507e600c8f0883230edc302859b00b20fd43fe837d112e28a45158a2d11ea48e445e88bf03220044531835903f21f3492387f307c507e628e875d0c1e1814b2585a309a217a4567846509b60f8c26485f507be151c5ac8115066205420c8c3b70c0a0df41fa87fd112e28ac45e893d05c2166c2a78837040a00642a783b706fa1ff417092d92ef22f3409483670b56416c15281910f9a10a4355832503f242e496b82d8840b153c1db860506fa1ff444b8a2b117a24f4170838504961d7c1c3842925b22f340948367064a468c77f82a50f9a42e41ab94d72d3e517a0d8c35d2ee6571c3e6870b1e2e535c08a94a9155105962f5835d073a53444a887cd11ea3b8478b405982c206c40b28059040a0edc30289dd09e20c9c1c2859b09fa0a0c008860f05260f8cafb8a3d09a2143c214844d0ad50a4e4ee84f1064e0da42f583652a0649dc51484d12472534c43f83530f9a0c12141c9dd09e21d7c193880d02525a945148a2b127a5f9421383e308520a4c15f420593ba13c4193838509fa18441418b011dda27cc46283e3002210a43fb81290326109c851893b280a23d4bdf88cd027a023489285b106b106c602c81b102c106ce3dd86f9101619f20b2c16100b2597419083b5076e166c30297e507c6059415f8a292a060efc2784165876a166cb2e83b707c60d942f586050032540c514923910fe1f3415e405982ca06cc1f1820500b20064bf3405982ca01642cd846b09ca597496a83b6840b05940d983e32cba0edc30280590b3611ac1b097e5090e13920d9c46b00b2166c38d816502c2165c76e416589fa05941b9837506f6139400c900882cb13f402c859b08d605941db83930366134479483e30bd653e438d84e52012036c00c824b03fe016c05a86fb2d1611b43ad41b380b2166c240846a82cb01642cd846b02ca0f8c0b083851e5213fc8048bf10031059638d895b11a23b7450b84d1022a48dca4d820480b305840b287f700b20c841c28b9506ce4b749e28b6500ea06cc3f694aa80b305941c2846b00b20edc4388361051613f41be880d00222e541b39009064e13c45b281ff0ed610a422685710d9a064c479892b225657ec49087a30c360a941b1416582ca2e542784165870a059414c900882cb11ac02c83b706fe1814214816509fa18e444d8a2911ea5f942bd83e28c7311ac02c876b076d15ee7708a8482cb07fc30281930af50166b0480db0c220e4c54681612cba13c43aa88a10022059427e87f702520164214457b8ed60dfc2bd889a86c717ac47a8363119a57ec3858115016a5bd4258407380e643d2318c60113a500362f3800d12fa407a1a6c5eb069918be1b28917073102c60588356851726ec1454363a47224941b188831b3e08822cdc0710171163623284dd091115860f786f4825715842c6812b0b363f02312ce7d296e379a1dec639077918768ba878b22ed186e05f80c909a106ae10a80bf0355186610a80bf2b79184e2ff8b248c1b1a349fe45fb8bf645ca179c0bf05e517fe1d7804d247917f67388dfc8bf742c42fb813b27aa3e822fbd0b122e604e484045e59a7658e472c45e38da21e122e4c0b9042a2c0414983f50852064c35f83ab04d917161ae823f9e4628620d7c36d048606bc11f45c386363bd22dac5eb01920d322d2c36d29a22f643e689348b3f432c7ed8137212d16663a285988377167c7b09051037641122cfc59f1eba06f47ad459f83821b922cdc58d08123f422ccc3cf26d1163e88291332fde3e222c6c5610256107c2038fc28257108c210812a8ad7136ca7e45618cca5114212840f239514ee45188a110323a0c5548308862751d4189885702e50f9e1b683e68a330b74156832c89cf28dc8c64469871a11a217bc2f715761ffc31243cb90ca007c435434d8e323fc456742f795760bdc20b83ff1f850bde7dc840b235d0a061328e0302be0f2a132c3cb05ee395413288c71ca5099617b8e5507960a041328e5701b2253c91b834d2a1a16dc4c68ba2869b0f2c3fb87fd151604cc6e6426585ee395414083cb029f17c42d0851d0fde053c1328b8885ef0a041e582c712a2036478e8e5726323732140c2f71cae0d3472a80b906f217ac9118d3906da0a047298e4706ba0e746e58951101a0cd46e6434d8502394c46383ca85ef0e4c06d94750d3a1fdc1ae80b90502394c1e58b031b9a391c094837510ee056c72a8b411a720c2415282ed2b165b6a140ce472c2e395c1c98595107e02e41ca80db28ea1a743fb8281137639542f58e612a5a2cac08a87cd1a7215bc1b686cb302a) (q (ReplayFast.packedGroup 6 0x510c06d82030eee51d434e875502ca38ec62d84e901da09c4133820d06ba094c62d81651c760e4c03183a915ca390491d96390e1634bc5a18f8712be08241e296aa81db0ea41018c5b02ca38ec274916d0c5203b41299059041a081409783d502163e841ba80f1310d08362f589bb1c8108161ae8c5b02ca38ec101947501b61a743aa84e90726018c1d48ae51c8248ecb1c870b1a5e494c1848209019e2a1a076c0ed02ae17ea101d47501b61d540b28e3b18b613a41d4860900c63604b4580e30e0a1c0c0af8dfb1262402c15c8c5b140a3e1c697416598b60ea489f8d8102ca14140d48dfb06ee0e4ca3a80db0eaa1a741ae80e31432253c494936304ba34bc0fe8b9101c106a60af83a882cb0ea4a218e29075244fc6c08a6718b5049e71782c71c7902562f589bb1c55020604080951c8a231c1d94095876602540af8dfe812b020462f85eb02ca04749118d33012a049a0b2cc5f0bd60c740b28ccf0136021c5958f91012a34ca0b2c0630bd606a46999639244a38fc1478d84824f317c1b6839f12a2255419a82bf2b8a397c48d810b065205d46c2881d199d0256b2885eb06da0ecc3058c5f072a0d9447a9239066a5cfcafd88cd248e220408e8e2d016a04543e6870b02ca17b42d7960d09be169406182a104520e3c5ba86a48103390c0408dff137639140038ccf18be17ac5958d3303020db404a81150b86042c08e900319d2621c3e6870b016a5aa204ac5eb06ba3b7411f870b28ce3612040c15f0765001e1008395000e06e441b809518be026c1968080800f080472285eb00c6001c1bb8d8524a2317c5958d32800f08047228e350b2a17ac1af95270736378cc43894f12a2254c3e788f511d6233408b8119000e208462f400785c22dec031812718be488c05b8d33000e01bc4678dde8403585c4f041f98b9662720fac0c1205503ae075828483af1864ad04161b13640040b041ad8c1203440d641c5abea31740fb80b8835b14347a940d1a28a17bc30488c706ba2c0c085824b01b651d4b4593cd0dfa1c14381958901a2092cb4587050dfa51d440c8393072a0dec43b830916860b8c3f681ad05423c5c08a853b016a5dba0d6d5fd165a0f2a068c5ef072a036c3aa824b160627cc1c98a8d228a0d74085837b053e0aac1cb894f12524d8c06e82532d3e3d34088976101a212d429781ad16ea41f20d6cb631ef607d46668b4117f1069e3a0850c83230db41c980db28ea1a7410886ca8217042c6d7815f0949042e61984a5137637140858dc300c606440e283732492047489f86091b8213a4b1c8d0d040e0db4bcd970f2a52069c653839f0d7e25444aa853313e21c2c3ca8b430eaa1cac0d68248838b26ec6e2835f02160e541cd895111ea30cc2f58b2b1bc6621c67481511a1a1f3405a870b022a6264653809b065a5dfa0d6c9bb1b8a0b1c2524191832230ca085c9bb1b8a0d7c61984a5021618240d68dbb038a29ac6e041c59b761294085888f06be44fc6af80db28ea1d543188e72835b30cc4dd8dc5021606b46e096391a1a12942f5836d28ea204c06d869d15c60e4c304887706be084418481c50b5e1fb4b2b95fb02a202d408a98992cf21a9412241c59ea612920d6c0ff0949042e25281ad1b8207140858dba838b0474b1b41ad866e371a0c8c63b1b750616a1c83dc823b0dd41bc8dc680eb01d4a35830b2cce54aa04ac095299e38d204ac7fb1002371a03ec095013601b422b40718cee05b4296846d07b90166038800480a305d40e240418f9a006608a856e800b058400c8051000a1844b049303006a13c43b68429008213f44f98193225a0eac214969d09f901061b382ad063232e43e9400580a20d9c00c8385000a0a4402c82ad06323c840eb951519724cfc16a84910eae1f840128099030a01040d6842930261a5c96e4059800a0edc302887100a20d9c02c83f509fa0a2c1be949710fa17ac1b28a29146223d491c887f2b8e1f3403e8cc505b211ac15283a10436252a03ec01905160edc02c83f50c0a13f4a4b8a292472571c38583650bd621fc3e68a2b117a24f4518837d000a0a44438805106ce01f411a82dd226a0044152835308d6183c28e894b2a3e086410d84d12f4a3fea03ec3252b8e1c2c1b285eb10fe1f34028838500062dd4110820d08d64364a8f84d12bc21302002c3b7070a0164278837f0b7a28ac516893d125a01f418c832509fa00142148193084e42b4bbc811f067a0044ad880dd0ed6098203ec4f100b20fd41db85bd145624f4514923911ea28c41bf887106ce04742f58365119a534c43f8119022e0a9415687d10f9e252c27e80050402080c135405186ce006408a8051076e01f470a84f10b7a28a447a88cd023b26ec1f1407d80a20edc302811500b20c6427e800505160df42c540518032582401a9475085201441649401075641bc08e969680a3006401a84290c224c0c3b8960906ce0e1423897af08d601f473c83e311a20c3426882cf21b217ccb618ec90f5100660c886110abe01640c8859b07c607e408a820500a2036c125801900b20fd4136832508522354a9b4051849e01640c883e303f20454102824b00320d9c43b838501b61de41368051226a08ac8be40518fc20142136c24b00320d9cbd7424f80b206441f181f9022a0814125801906ce21dc2cd822108d61c6c4688cdd09a2) (ReplayFast.packedGroup 6 0x39e414a822902e6326a05ec9e113760d7400380a5014203b4bd38377017a45142828589019631742f5947501b61fdc3aa8a0b07362844c4387d1129e25444a980b5125224e447a88eb0e122334085811917724b64094847b028a0bbc073819b02f5032e05297a7000e278405e850506ee26ec1ae8877014203b4a3a80db0eaa28644a78951127223d406581fd067a07fc06892d900de042a068cd312bf64b6405a87090215032e1bb964c817b0ddc4dd8007014203b462c8e3d0bd64b6c91194d117b217144a789511a5a1f34385811511ea15bcafd810b016a038cc4c863d1991001e05280071c7e269c040c0070036361404097a71c8a09ec96d40a5814a02f462e801b1842314c050819f181e0ddc2f4800718be02e41ca8ab925b62f64a6880b512a21c2c24287cd11ea5d8c46681150b4a15bc966832d231102f600d80a518420ddcbd380b918a65314c028c0e814b001cbd380a5021618ec71682810c120e344518755017a0c7c71540bd803635ec0718377000e38b42f5952329a217140208d26814b0d741ba80bd014a0e5c4a888f52e7e032c71585eb168257ec4668de31a4e02d408a87cd30aa1692065c00706ba0dd405e839712a223d4b9f8e2d2f4e0a0405294c51d42075ca2880da817b0dd400d96371af50296003835d06ea0284076839712a223d4b9f8e2d2f4e253c49c89290b42036c4f087552cc24b62050d7a70b5e5e9c0508b030216029405e835d0036492454694750ca227843fb812916720ca41cb894f12a224a449c88f505da0cf40658c2101ca2fe2065c01b2e7e330c0b88d7a817b02941ae801b2f4e0284581924918b25d2414040a5af4e028400d80a51afe16bc06840a581fe5e9a050c0071c7e001cbd380810c0e16a4b098e2d18be006c5338d848037028400380a51c8a006cb2c8c5e814b006c05088752f4e001c0408607162638b43f98ad7075e126480540a187225e9c304801b06b602f4aa98b03014202944f0810b11420dd43fb9611129e25444aa82c5134223d44708c5d025202fc59584e90c0205342dc8355020102f607680bd2f4e44fc00d80cb0172596471e40cb817a5e9c00d83910c120d6c58980cb2c7202fc71584e9073e253c4a889551656238c4d088f511c208742db85b901ba05340808ccd04a62b1cb0380fd13c209fc2b182b5021503f630488770b42402c096813104661562065ca9118b902f6bd3839115c90296bd3913f0172006c58180a102162d0471e40a1a27e1824052401b8496001cbd3838f0036303c62f8877227e02e411d835d18ba21bc928979b02160a941ba8f1d129e25444a288f5247257ec466901f2b8e00c4050870d202e032a00dc01b00c6494405e810b01fa03b41ba9637242225444a789392f4e0e3c11d80630c1604744f083ad2e1e069c3958a4f041208020d3c0630402081c0d34201af4e0b1c71541a7af360ac45b4411d80c65e6c15292d881fb042caa980db13c203f4129811f2f4e0e3c30588a10fee0dd4031835d073a253c49c82ed054a5e6a07ec10b02ae09c4bf540bd800e02f4722806324a20474afb96371c5902f6003808100c60d74bd39251021602ce13d96da814b069c7a9401baf4e001c699913f1a5a0e3c30584e9003634c445188a10eaa1a743bb839f13ca255200dd7a7000e34cc89f8d2d1ce2349c561839f0bd621f427497a706ba0e3c3058395129e25444c588f524720b1c00d81512b8e491c4f080b5017a02dc08a81170e161c3438a87cd0c0213041eb833f01da16543e78231012a4b8423197b90991025631482c123a5001e57f80070402303c10c860514a60254930837910e217ac07e9237113205943448763073a2f64c15895101662e8c39087bb0436045c4cf88cf1241001e3fb8219012a08049308379111e5e9c0528ac30c0a5e4c67d816502162994645809b010e0e74110895101da0b1c00340a584320de40524219812a080493083792f4e0864076839d129e48dca6e89e10c0a0494a8682890215086604a82011a620de4b0897a70c160254bee8e3d040234c44a888f52f4e587c26f8e2a8403025410c822b1c565fcc100422b812a0864bee8e3d0f7a0d74bc88d8284430c747d8421981b22544bd382190216253c91b949b044108661bc97a7043203b411580d8847f1cfc565422b929e254491b94dd04430b1c4f042178636085a093c12712a108661b6835f06f20cd4a3042018402025462e8a3b2f4d080604a8c5d06be2784301980301da0db404a8c5d14a6059408583352ca102561bc82010432075c55a8ab901290866bd397dd06f2531462c820dac6e0992102d25102150806afb97a7040a056c28280ed17220802102d7dd06f25e9c6968605040a03b409296110216253c91b94dd112e0a244f04205918e5e9a101c60b201614742d08a8b08de4acc0d9c3d9078906a6666901f198505961bc835f19d2378c39e80c503665c42097c165240a04bc907416582ca210442391fe82cb481c42191f2825f21148fe40ed98b603b472181a91bf60d74097922b1c7504be0768e43035237ec1bc812f1a5e0834911412f825e06a46fd80ed1c860ea4a628e410f7a5e4c6c0412f81da390c0d48dfb2fe638a2076c3a9288603b41c983a9025e2b94720412f9c52316c06d875506be04bca638e3a825f38a462d83a9227e23b46c040ed8752))))) (q (q (q (ReplayFast.packedGroup 6 0x8e0118006814b159c2df856480b717cc2f5836511ea48e426c81532b8e175c2754007800e028462180a1000e02f46fc89bb1bfa58e468c85fd1be6030c0508007137637f41b285eb02a2045424b85ef00b637d40528dff0c1221dc2d0851d0a8a0e9410480af2015030e0508007014a37fc02d8df5137637f424b860910ee23f451192470f9a1684805823301fa1d944d240bd800e02840528dff00b637d424b80c3017a37ca061c0a1000e02946ff8497227e35bc07189bb11ba37f202dc05b0142001c4dd8dfd06ca02946ff849701a257d447988fd1316288c5678df9227e036c6b7860105e1016e00380a11be6153c4dd8dfd0bd602946ff84970186039408f81290216094c06e8c4300b637e42748a0501cd016e15680a1000e310c06e80a51bfe0e344dd8dfd10ee125c89f850528ea016c06d8b550e12346413c82370312085c8378cb281cb001c0508df30186153c4dd8dfd014a37fc24b80d101ca37e4b1c80e783223462072c007014202946ff839301da16542a789bb1bfa125c89f947501b635bc34e876d01c6016c68c873f06da1b2c1a880e5107239843e1811505b2592419640e58fa606243fa85293029016e00380a1014a37fc24b80db0eda1d5489f8d6f28ea26ec6fe85eb06ca02fc0ff955b2a4641b402d88f906f6021c3858927021632cc10f87d3104e178c0ba8b2e81a3001c0508c428187001c05089bb1bfa17ac1b28497014a37fc30488770726036ca3a869d1886204c2d784df1ea6030c0a981512c7e02d408a8d1904220db45718309048a1fb4c4c96790d49030e47c88e111e6268400380a1092e02946ff8609137637f43008b03021604a4a3a87f71ea613542d78c430bde17ac43787ed0186583428a85691332131450296b11a323c5c65940c3800e028424b80a51bfe18247a984d509be16bc621947501b61a742f789bb1bfa21dc08a80c303f635bcb4593a501c61c0c4ac853f2ffd030e0508007137637f41948b05290502960508007018637e405287cd188626ec6fe83650bd658e468c836d0eba034451488f524720544afd95c7022a02d438598991966026cb1480872f3a3f8c7d882a104ce09bc5ba40d18142001c4dd8dfd018637e462196391a32018ca6f817f24a24a32061c0c3000e028424b89bb1bfa3e2c06840c3800e028406180a1000e039c68c80e5092e16846fa86030b5e03b405287cd0bda310c46895c32c7e018c6f9870b11e6141491b860b29ba525c946810b0eae03fc2ee846f021212c429c80f882135124bd240ff8a4e2cfa07cc4c1282a0f6419940e78142001c24b85a11bea180c2d780ed00c6039c0508007092e16846fa80e5298a37f42f583650c06162405287cd0bda310c4388a29145628b451788f5247223ac45f95f502a257ecae38df3022a02d438585050f7a62642598d6f1966118c071876b1042134c4a440e5800e028424b85af01da02943e68c431bf2039468c89bb1bfa0d942f580f9145228b447a923913e20544afd95c7022a02d4385875d09d262649358cb281f3028400380e51a32125c2d08df50b5e03b4031860301cf5374a4b82052519039605080071bf2310cb1c80c281a318142f580a50f9a001c05084970bda310c4388df32bf2384c23288f911fa171c4c285152a0e1632065c1331052565a052c00701420294061c9bb1bf902960508007014a030c06580d11bea180c2f583651886491c16f96ed142e042c68c9237000e028424b860b09be37e4a81864f1add034600380a1092e1474325958f058e28a40bf40cb8186029400380a1092e17b46218063019637d4303851d2dda5c3468c8115040648f42a283d90a5a2a84237856d078a5352065c0a1248e285c91b806301da17ac1b2800718860b7cbdd810b1ade5bb49288d188187028400384970b1216bc2d080ed2a5e37d2052c0070142310cafc93328143057c02c4081818259c200dc51d27d9001e00389bb0101001e00380a506ee02841ae839d129e2554494898b127227c406580ed0186317400d89e106ee1d8410780e308f64b6200dc0a10186001c00d80a506ee0d743c3839d12a223d40e28e2b2f4e182443b89572015030e052837706ba0e744a897a7058e001c00d80a506ee0d741ce895513e2032c07689512472256c92388f52bf602d446681152b8e1c2cbd380d10f9a00c44a7886f02d21e1c072870d0e1619743e687cf10ee1e1c97a80c309aa1ab4a3a80db2d1618cc3aa8705057222e493587952656211c886919b05864d72072c3930bde182443b84c107ae127c259846d021103460528377000e006c050835d073a254491c95c70e16491c3e688f5119a0454afd80b512b61e1c0e2839518a6349cc4c81a905425e8a065d7a7014a001c3c385af0359029600d8c21000e02846c1839f12a248e447a8787072a256cafd88cd248e571c67d80b5022a1f34385989905425e8c64d40a187262b94bd34007800e0294bd389bb0142032c05e8e3c8197032c050854f13765e9c068812725b503460508007014a02f4bd340cb8142001c052801b2f4e35fc05ec5a1228902864dd801b017a360c05297a7000e006c6bf85eb01421414610835d072a0e4ca3a80db0d3a2cac67d873f16320db417186cb019603740688c9b010e03e47d880b50e120cb2068c5eb0036085cbb192490675032e1298b11036e) (q (ReplayFast.packedGroup 6 0x14314805d0dc618d4a1286e1122a19b48aa915f043e45ca02ec027000a18a4371805d257619b40ecc30d03b1017603086e30cda01748c482851f61017636e863500c21b8437181f1074a3d12013c66d0dba1b8c013805d0a22076c95d830d0735076e7c7912f050a08aa02ec6dd0dc61444013866d0c6a076ca12805d045718a489c405da25e087c89840278c6a1b8c013936f0dc20184336805d1f6224548a5405da31208ac8c740278dc21b8c36e802700c206e402e80891f610e96314919a80bb49ec337866d0ca62454874905922aa45fc01d805c804f07fc36e86e3004e19b41d2830d861a091414291b0874b14441cdc62903b3224c39781998456474a013c6dd0dc618dc31a94252d161b8c03086e1122a19bc33486530372092c87483d505c64f24013819911fe1e0ca3b91408333452499541178d22045a086c10d23663ed412291aa821b0434142822b239104367df821f1f8d018633681eb03de1b8c086819906fe4584370914f0cd645a41cd93772156194c36e866903b2459431a936d26de62348b580610b0e49ea086c1eb074a07bc371810d22e50e9631486dd2af5018688d8ac500c2459a1d0d3b9297d0e6e7cb822b22ad070e0e1834127990e5e140827701710dfe36e837f0cda1b8c31a80b9072e0e6ca1280891f790e6e1cb866d0dc645540f68366867f04a419f43978dc60874131866d0dba0dfc3358635072e166c1d783f2872f0e5c0f581ed1f490e5e7ca81ef22810e1e1318fe086b70d6c68d437f8dc609b21bdc6170a7e0d6631a835900264b1200fc01f03590da61b48fb1232a08dc10c918f275e467a1b9c37b06e6098c1308faa86f746147d3827f23250dce7d18219230d0da67d8918904c6465216bc6350dbe0b5a1b3c367043a08dc7de43679f8a098c8d84363a86a52fc452436186c246fc10d91c286c309fc14291f0816302c42ee425d84ba21ca1adc0b71a750d6631b83d708e50afe15f88a086ab10c429c818507f10d4e8f9821923c50d46102824d10990d1e07c824f01490cfe12781458112051219ec095239d0cee13d8333048a09248f943379f9e08ac8e74335892614fa199cfc5239e4754314821b23a50aae21f843d1ef90a661558299044209e48ac43258a0e0162190c24f01f23f0218ec24f1fa90c667aa820f1ead0c367de821f1f890c1e7ed82791f790bde7a78f51043e3d5213dcfd51fb609047e240a3891a1db4051425d8c4a0bdc3fd8dea821b0434a2383471f4106660cc8253036e3e4a0cccf97050a453a086d15f048a3e8202ec05d20ee2432054c10d008a009405481592781061e03693ca8297010c1ee86352849046604793eb052d045e00b82e7140d02de221839f12a20c1c69e81871a1e0b1c4f088010b2a061c6878375060e110c608839f12a248e469e8953117a23ac47a894f134224e4494884b0fa21f3c46695fb2b8e0b1c08c8117016e278496c812904e60cf409682ef014a03c40a5825d0df206620c3c307073e254469e8953117a23d413d8d3f263227842ca84430bda036ca3a87f7109a17ac18685ad040a08241408c8d0eda061c246430d8c1218ac8cd917306363c149ef430784f634fc182c39303ad09ee4dd8b731a7a110c1bc9803073609ec69a42f790021892178c9cf05e2462c2ae919885e3154c273407d80fa0472175c15f00090ba62d98aee85bf16ec2db969485b7026c7e242d582160b5216cc69f30dd0b561028796859f5134279869d02d90b0e1ae852a857f144c45142b986da58a2030c6f900c10ac62f689e280e3181c03894d48557454c8ad821f22dd0a668a882412299023e1fe808e852f0ff4364429587fa133a149c3fd07850a461fe93fa851f0ff41e3428b87fa132a144c3fd07d1001e21580068107020c00342858836001a141c6c1000d09fe20e800684f31064003408b8116001a042c085000d09de277800684df138c003426d89c2001a135c4d7000d099e2ce800684cb13ec0034263882e001a130c415000d01fe03f800684a71084003424f8b26001a126c591000d09262088006848b103c0034241881a001a11bc40b000d08ce20480068463101c003422b880a001a110c403000d087e2008006843b0ffc003421b884a001a10cc423000d083e20f800684131b0c00342058d7a001a0b8cbad02e1080e1208c4e84031dac3a6412b8bea04aa02ec05d0c1907fe21c851a83f7156c02c41d795ca01620e7c5eb09b107365dd906e83970e8c54741c58cda185a038c5ed0c0e2a2c28e923d0d461514962800900e106de2098006835b4e0428e8b708213217c08441ab902a148a0d4c4530ac105a60b480b8834f1c74a9e419f8e0e17720c8c3292c7502260448006831b1afc126402ba57600ac2178431000a17b400e862a82f71ec405c935902f618720bfc5750af2129a0bdd3590f1a1e3c8bd401d8d4e01e400e402b809e4aec01581cd0d4e11dc0e581cf02f60f34b1380d682f74aec217802b039a1a9c23b81cb05d505c60d58d3e82d306343b08c2e825b16540a2412b8fbe59ba093cb51024e04e409e8f70824f4234839813b1ed1047613b8461000d042e2768006821311542b040ff8be2016207ec003259a124c80540f987c2001a076c2630021039e2928a9281cb18140b2408d811a001a068c45f0256001a061c4a725d502f622d82f7000d) (ReplayFast.packedGroup 6 0x1b4021835483db420404d81ed03d2421a25ac20f04a63f621acd1d504323f12118c23123c63f5411b91d2846308c41298245239d08c67e282311f9d09463dd811682430f544b740e981d2048412840e982ce22ac46b80e885b70b6c1ac44b38d2a0d9216dc4b3048a0b6a259cf9504823e6a05dc10b02bd02ce05980bb23e609fc8e044b18e323822257d0bd043a430a252c37920b5126603d97970432167a1aacfed06a90d668b78f9904924562093c157024d0ac6116824306b509be47480630a3a0ff41ea85dd06b20f7430b8009056109ae137826b0001118e1fe83d516290b1623182c4892f0ecc248c3c7077d04361d984af0ba60efa02fc10d00be04342488fb7043a3f02248c10d046e098c8d6448da27641ac12a9200841b386410680b888871bd4585844316c1068e455890d0345121e1fe85cd077d11ee079800088d7422409c90ba88c711ac107846288d711ac11881b7235d11ae23591b488ef09e48ea421f8442087c8f9447184824712235c21f2395118e162824104f246aa230c295132a09d20b7d58902dd0ac61ea82b100162a0a22fc26d04de02e222ec3b324d9116e22d800109d20a0222dc4dd09b602e200dc3fd003511461fe836500ba1142226c51d0851006e1ea801a88970ff429644438cd633ac432442b890a0a02162c2c5236646b411991bc858b0b148e4822123bd0b1610e826123a1016616280588447088c02c40d581aa01621aac35500b1070e0e1805883b7076c02c41d983b201621cdc39b00b10b3e167805885d30ba402c40a381460162158c2b100b10cee19d80588853513402c433386660162213c89300b1007600e805880e301c402c44258a960162211c4f300b110865778058847f08fc02c41f983f2016220fc5ff00b106160c28058883b184c02c441b9ea601620a7c14f00b10c5e18b80588833166402c4211842201621c1c38300b107860f0805886830d0402c44178e5e016220ac64d00b10b1e163805888273ab402c4411aa960162207ceab00b110365578058875f0ebc02c440b9d420162204d45100b1101e91e8058880b4e2c02c4403ac260162200d36900b10ffe953805887fb181c02c43f98b4201621fac5af00b10fa62d6805887c716a402c43e18b4e01621eac5ed00b10f2e3048058878f182c02c43c58a0a01621e1c50100b10efe3158058876f189c02c43b58c4601621d9c5ef00b1057e0af8058875b188402c43a9972201621d3c0590bde1a549d1861f0efd0e96570839711f63de21cbc13d027641d21bfc06d21e9042e314805880c30184085800080471174011436f80b2034426a833a86cf27f402c40558fda01521b2c6f5004e1bb215dc6d105750d3608e90d91ef50c7e8b68fa1043208dc8bc988d22bd0c6e7f091e9046e475a183c51f00a90b6e10d915a84cb02241328100858b0dc4a7a92a111de1f0c291410b82160e5a12bc21b041e3e5a11dcf9b22c6094c8b74197a3fa476c120920482bf02cc05d872f04fe47ca05dc21b050a4712059c3071fa9017e1298231036e3eca02ec6f5004e1bda01ac36700b900161b29531143e27c44c28a17131648dc38c886f0bd2119426d875d0c0a0d3493a82570b7a3baca7889990f22132405d82210aae017c07488d905110006002815f188a02cc61a800118d600d41bf830518d100064dd800502be311463485eb06f20d7452d800519d22e8c6f1865d022a1f3491e80010c06295cc0180c50df21a242bf40b3800a057c6228a5b016631ac0cb8c691e3a05944a88603058e00420cbc00502be31140598c6b06ba056c1d38c6681670e4c00283750166304411d8c6924222544163819713c102ce01a80b90726075c1624035800a00d40af8c44806b001416d8c3506ba00d4008814f016631a216dd31913c200d60028035186a0c7c634815f05b500d600294750fee44fc6118129063626ac4a1842717f626ec01a8c6905b731140cbc2db186a0dd409485eb10fa296c908900319d2621c4a789510f9a1c2c32e80b528ea24e44d088f50fee0bb417788cd0552045418d80b91d9a0dbc3869899098e065c5fd431b800a1824756834685b7153c002860906fe3ab416080f9231e0b6c18d8bfa86ff0ab41ca838d10ee02e45488c1124a2062410b8c23283a0ddc317436f8b2a2a4460885eb06ca04a41ba880120063984674988714221f3408a870b016a1afcc4c8bfa858b0b1463442978f1a1a0414a8997052d0b6e0dc808d05b50cf63ae91d8866f47ccc4691d285f701ec355811c85d70bac6068095002200144dd8c1b30120bec60e837910350bee00293190166302a04ac09505d63032104c4cd004e1bd204ac005066e182460c82fb183660242a78595067a44fca3a8ead18122b643fb80f906ee02548c78a1119d2473c35582090e1608643db8bf303d23f1219ed62d0172165460d854f000a491cae387cd0e163b3416080d501f209b419e4337866e306217dcc19000a0dbc17d8c0b15620cdeb0b8c1c85f730641828c1d05f6543a186c0c917e50b9663480c91835076e03481da84ef467c8c48221231d05e632d8178845703e48e84199861a47040cc8fd4833f181417240b18162067a0f8cd410eba49f20edc5ed012e3d342d08b1483871a5437a86f1292233ac0e1406184ca09dc140405d866e46ea013c02700c20dfc8ca4027804e))) (q (ReplayFast.packedGroup 6 0x42c19280bb0f560f14031847b0165032617280bf056102ee0648427064a02ec064810b07b20c9412789e1019202ec085817903b20f1c1e28325259a50ec336840d29aa107c185869727e6214425b4179878a0c94acf80db049e278413380c90176042c1e386e70da205e406b921905ee50ec20694d503ea107a0bcc32502f243fc0ec41f582665c120bcc3c5064a1e9412192cd03b1032605d810b019211cc19283c516ae0c9404d83c502f2090c3d2848c82f34b340f3821e81930c941e280bb02160324a3d92cd08e6087a064c0bb021602841e2832503ea1e7c3cd8409019211cc1ae8b570f0e08b40bc817105c6010c14c4179813606e48f991d3221a05e4342865b08c624044f089d730061b1a158c2e5018234f20fac0a1021602ec192809b078a2d5c239849d0f4a1b9c15881f50759127619287af091b56b410f4473864a0d3e127846313c102ee19280bb03ff118c76340bb864a0f1405d8e89030902ee1db810b078e0f1419280bb03fe4b24a2393ab311a1a64009815d2b2e0d3c0d693b908e6191c41a88571f2102ee19280ba88f7061413d446387f2118a137c11d04de0342190c32113c111de085815f089762340cc44438a3a0b9e22882e683870fd40dc809b0886112c0e186a503324f7c1d5924525764eac103964e889706e404d844b08870fd40dc815f07ea21742218471a88e0662225c3f501664e5435243f18796104a145c28b135a0a421f3c3f5064a0f8e1ea8490839f0f540e743ad84860eb210fc21f23a50f6626a833a8633010ca7642f3843e474c23b91b0843f087c18c40c985e600040648c0c8377094c25a820f0aaa3dca079c58f01e606ea1d6c22d05d50c6623891c081e703cc07a8318874347748f782371fcd088e3fb8222870f0f1c20d437b8fe6045420340178d061b1c99e801686e7042c8f34369878e05721accfbd0432471219ec0f906790d2e861826121950d0e08591ce863f46548cf8233231d0c6e34a92be860312bc85f42e787f204741e183f901650b76236846f01320fc4012401f87f20ff400f427584ea4a4c33342bf87fa0f841df42ad95c61012128c2a314360a82110c22104a2087413091d4844346ec11091e6812b028415683f907d262341f4810b012a026c01a42ad821602541f4809b06e60fa408583f50136025405e832d07160b9a114c301106d062629383d50bba44f49c640958142042c1f4809b07ea0254196836881d70f2c15f4095812a0f6407583f913c214e429b83e901360fd4156831b05ba43640c48229061a487c1a195cf063d0d0e1a18701093a33cc677961719750d0e86c80032c5d08a686c8003045208fa18dc3e901360d0c173830d86360d6418682371fb50c6e8f391cf04923f3a173c3f907d2487c9b6947d15d9025607583f913c214e429b83e901360fd4966831b065a26ec1f380d7012a0b9c7ac837b06950b9e4f0809501ae026c00082e706f705cc7ed8fcf243e0c36119835885cf0c347ac4095811a0224602800111a20252075c5390a6e0fa404d83f50dea19b437995f10c7e1a5434d80eb259a0da419685191376441cc0a83e70d661d443d997d9053503ae1fa83e90cda1bcc34a95f10d3614e429b83d905ce018c18d832d04521464883981507ce1acc075829a84534364114806e86370fa41fa809b06d10b9e1fa83e901360da41f483f50cda1bcc34a86f519a643643d985370a72149c28c8349075a129a128d1bb236208cc8e242218442473a01bc037020a0c6a0d1c2431dce0baa082c10b006e3f848eb824523f1021619a81c4806f00dc7f08105050a021209cc60527ad04161c391e8810b042c8fc407f88fe11ea01bc251006e04e403f92bb238e0dec89d816700ae0e840dc808509761a4c8ba82cb05921bac2039095205a0fcca3e8ae7286a52fc33f90c920d6123490582e7020a027c0d143a1874255148648539026e42521d0d2bb22760ecc8f8825323ca124c12a920b074251f44f0855521910e8634883fd0bba15d486482e7002e24444d88137120a42542a0920286f7471c128803702726234398822789260ea20d5c3e307fa06ac236822719d60262128c0370272471c0c2c8e907fa0dec0c2800b00124b1425686350a5a107209ccf391e1619b441940839396588203fc0371f763f5c336869900fe57b41ee407f87663a5cc4683fd07f21cc424983be806f01fc7dd8e9701063f4c1078fcb006e3f7c2a08f6b07420ecc2498255241609441fe85dd0aea04e47ba43a18cee0f74005800911d212b4225403781063f4c1078fcb1d2e00dc90583618aee095435194bf06f64b14004818484ab0ecc24983a0806f020c7e9820f1f963a5c35587bb006e0ecc24992bb1f1a09442a783fd01fa177425d857501d23dd2128c9e128fa15547ba403781063f4c4238e970d564b347c092bb097600dc7b588e907fa0dea041c3f9010503a642082508107042c7e58ae71ec650d42618fdc80ff01fc10c810b23d101fe1b0821b011201fc041821923c203a41fe8f31257644dc12a837b030a42440058009026e12b41db92d1218909561fe854f043608648f08f31011a02241d98493078a17749dc80b90aea482c10290c5022e04dc3dd90910a8247da074d21f226e1a1ca3e88e915ce50d486284a320ce47d48148255013e03a21b0c2190d560d8408591b686ab) (q (ReplayFast.packedGroup 6 0x95c0e2809a80430ecc15f40158786026a001c015000610c40e2400383720054010802b008e000c1ff85d30bb601bc21086a703720fd421f82ab009e0cb4a0c8f7a80df00540108401037200ac023800315c601bc067843f0556013c03e40cf87fe174c210406f87860ecc15f88ca808f1a6421983ff080211b455286c48057008400a83c3005610cc21e810c805700541e680150042000c200983502e60ffc2e9843f084100860dc8187002a01bc023802b00420f0c0dc80cf0536095c08e83cf095616143d640cf83720254037802b004200541e181b9023a0f3c25587b10b0a4c9c1a6406f802a000c010802b008e01bc0dc82a3019e0f844658f7a819f00541e1802b00060084023806f023a126c1e78e9903720a8c12f83b300fa007446586a7264e2faca3280e680fb06e41518f7a80df06e41e18435087e00f403e40478372061c00a802b0006011c1f088cb1efa013e1d58f7a808f000c00a8421003a0732015c021002a0f0c1d983f7086610f415f8b16804300541e1802100561a6421e82ac805706e40c38021002a0f0c0dc8095023900860dc83250006005421983b30786033c0668431079e126c01088cb02e500861fe891907da0e8c35c4003802a0ecc0dc8003008e0f4486c80f30936033401083fd07da1ae2010c1b9008e4364079822f0dd6126c00a817b02920b2c15b82c907a20f3c21883250056000c010804f27de04440dc806f07ce1054bcd8780822308fc7908327176a0e0c3c04021819a0ecc1f7802502220082037c06f065903ce0dc8047002a05ec218832500560f0c07981b92bb61c02088c11101330f1c2ee4047837200540bd8149013206e431a83ef008e08f4164840e808f0b241e184012efa2cfc02382fd08de063c1fa8025056e2a8c08982f9070a0cb204cc01503720f0c0bd815d013219d4200817f07c24abc0c5986c82ff069417e415d876605720bdc3c307661a64219866f01320576236861f047a3ffa0a4c015029210fc1f088cb16d905260dc8149078606e408e802b079e0f44c09909d2b9e03cea7f8420809f02645f3818e802b06e407990db002a013c04a80b281e7005495d81b9013605ca00ac04f257606e4c4683f70d320ff4079866f002a00dc1b2906f006e070a079c6f304ea1bc200ac04f1212002400a988d037203ccae9977d05ba19ac1d740f387ee4aec837404f8372013cc4683fd067d013e0dc8325009e03cc34f834f02f6057433d909d0d6d05ee76784930e6250d2079c04f01e605ec95d81b9064a3df425184a1006e4f7c0dc836d014258a20bdc0f30926013c001873101422b9c0dc803725760a841c7825081e7013c0dc83b301e605ec33d909d012a53fc1df417b83720c940aed2bb02e503ce12b81b9064a4aecaed858f27763dfc10782531d2a05741d48ae7297e03cc0dd801082bb05fca3e404f83720c9402784a1012a08ea027c1b9064a4aec0d0804f02f6022c7cb8f7b257606e4192981305960b2404a8407066e52fca3e81bb13c1013e1ad81b9064a4aecc09944b0736013c0c782cb059202541958423080e1744573947d02b90e6e0dc832525763dea1add2bb03720c9433d8f7a83430f5ca108009002a50d41fe92bb03720c940d082dd20150d3e339886c869b06e41a6433fa75e09d49d842578372025211dc25704750cde12b916e864b01b4a1342fda796047212fd0e904be3e420a2c267028909d61fa840280bf116402f40df85fa021c0dc8787065a5e7404d8325042a0cdc8bc86bf01be43a45c282751d3a010c8aa40df9de649446c580df20990cdebaa845b22d90c9617e979d03721e1c3a7835b064a1d4c8be947b216a4052192c35b0f0e1d3c0dc82fd010e0c943a985e50d7e02fc80743259f363e7435f842c85fb021c0dc878707560cb415082a3064a026c17e975508aa0cb492885cf0baa0efa192ce9f24a10bf60dc878705460854150832d0136494479d8bdb037a09d476f82fd1e250c261ea8095077d0bb601183d313390a96703965d1ba20dd401b800106ba2a344f0887709aa5b6c094894f12aa254c49c88e111d6036ca3a8393067e1a743fb838905da0a94b1d830906520324ab88cd8811f1a1c02b97ab27d6023a12bc2571f3208648b042b985720a8a18ccd791c46381c27c8c4e85ef0174259968085e31a641b242e5817e356a169cdb91ce236c214cc3c705310ac611991f2853300dc10fc3d5077d07fe01b83a883eb00dc1c341c5878e10820bcc34f0b0102ee12789e080e3143401bc325078a02ec03d808d011200040bc87a50f5600dc038815b0dce07fc60292cd21fe1c8c3f24071838a0f1419281792b3e036c08580bb01120234031821f03ea01c420341f58d5627840d6c0f9066d01c61e381ad00e21a5c0fa421f878e099c1278c0300221b4401381ad083a07d403841c5878a0c940bc959f01b6042c05d8089011a0f1c0e281ff043e099c1278c0300221b440d683af01965c1210fc325078a05e40e281ff017601ec23b839b075e4aec34c866b059a0b4c25b41ff864a0edc05d807b12de11da0bcc10b064a02ec03d815f064a0f1405d8063021601ec26a8185067502ee1e2832501761eac7828179272a042c14c82b1064a07fc239821e85632df4231804313c24ca41ee83bd05e10a6619283c510d221aca4584730632087e192821e82f3) (ReplayFast.packedGroup 6 0x86c85e90bf16fa3de2005c01d218600e4865806d008a431c0058f79088e10ec85e90bf0cb21a1401190a100760194868884711120a2c0de85512176429c4b490d280cb0074861806d00163de422390bd0046428401d8039219610ec85f86850cb20114863807320ea0f2494f90bb13ae0194991828b037a153c2a890a726c2434a032c00b1ef200e48658045218e0074861806d088e42f485d83c912ba4cb421d90bf0d0a1654422828921a601944b490a680e7008c850806d003a430c0058f79087642fc22390bd008a431c01c90cb007e01e474e90a7037a01cc2ca8aad13c101e60058f79217607a4858407380761a1432c81112645008e01190d1059642ea011c00b1ef201b400e90c3088e1f3403981e08017011403d83a50072432c00e90c300f6002c85f80450046431c01b854121a201cc850802d038227442c089d713aa24043c189c7042a42c406382a303a20a7c76090a680e70b2485d406d803a430c0a48039219609e4120821b217a42fc0a58f788073007486180370072114c2864045803a042c8614039803a430c01b8ec30a1a10e422790b10b0207ac06382a3054200e4103885706da0eea01cd0bf21a6160c07389e0803b135400e83e907c5007601c801d217a011486582190466083c7bc90bf06aa431a022c039003a42f4761943d030a3de411b90be8073007485e80290072011485f82371ef23bbc025c1ef2175011601c802909aa00f61d4988c807300a400e90bd219608641198f79272242fa014c3e903890076014801d07821354131830107ee3de2014c01d007210f485f84bd219e00a41e084d5097e40e485887a104e20e9a01cc0390052008400e83c109aa108402f840507963ba402540398052007422a81c48053116c022801d005200e4033845509aa07e41e086e912da10a2014c045036e00a48634039a072110425f90be803b432c01c90b1007a40e403f8ff9003a1e3c866823901ad00f68658039008a00f485881d3214e1a1c036845b2fea1e1c7fc8973136606f4850403d8072011486590bf0d0a116c3c3801d097a12fc7fc90cf207226cc85881b904e2502a01cc03d0072007201ec4d506960f047ff85d307d2108201cd0cb21621e34867878f219a13541a5823901ae0084c3690f5209242fc25f9038803b13541a5801d007a00e400080b908fa4334bfa9039097e130c85f90cf087e1e7403c4039803a00f4865865909aa0d2c23a8461052a42844c9929f051e00e483a802108ea432c0399039097e42fc036837f2796433c0dc829680e72de405c81df047e0ee201ec4d50696432c7bc8045005e11d499289950529007626a834b21960f0401e84750042023c7bc80bd005e03d481c8073219e1a0459988cb0039023e26a834b007a071426a834b087e42fc25e84bf219e40e40339049216100f626a834b008a00f421f90bf097e023a01ec045007a13541a583c108ae01b4858940f2175023ebfa903880f30f0422b806d01721ed41d490f4808b3de40228ff900f203d481c937d074a0fa413140799ef200bc13183c109aa000423e90cd00f20f8422d8787011e432c05e86591196429c34381bf00ae0462047c43d0f3242fc25e90ce80f3000423e90cd1ef2098c1e084d5023a017c17a83d5057e0efc1e593ef00970c6c81c84c3219d011607b847f000100a626a802906aa42f41a59371217500a626a90bf060208cca1e90ca803b06fc853400b9ef2057421b8f79218e04f483a8f790216431c10d804b21a61a8c21790bd078600747fc80291d8616041da83b7001603cc02290a70d0e222486887c300f214c42ee407981fa242c05790cd207212140788000808b012c869807919ce42c200ec01d0226429c02284372575011600e8113214e232c7bc90c7043610bc02590d30ae604341db8542803b05ec355811d1ef2430c10c804501e6007485383cd218e3de410c937d0a82160481c90d101ea211c32b808f005a0b24850401d803a087a0bdcf7921860fa410c41139ef2044c0aec21b0293042c86341139ef206fc3438437085e431c85e802f11120434868404b8872432c21790bd0cb210ec7bc802f086e431c3418845074a012c7fc804501e65eac088c9d7253e0a42079c1c1037e428485d90a7216201e40da404b886e10ec21784392196431c42283a51ef203cc08881c1037e428485d90a72162012c0da4111886e10e4865843b085e42f47bc802f0d06431c44490d1074a0436166858081e7432c85e8659005e060c03c9039214e03c40df808e801703cc21c90cb085e42f421d8f79005e0f0c86383971d86002c004804500963fe485081c101fa04342ee90d30d06222429890d0821b4ee495840fd806e4be488790cf219a1e2421540f3a18e03cc5be90bd04f20fdc86540f39d86431c7bc8285043642f486580850749039e2ae8551218d033e33983c70bba129c19c408b8442020e08582f280fb1484214404f8182071a023c0f913c100ae04193988007095c0e2804704ae00ac001804f011a06e400f832080df3f347e385511f7d013e12b8047014200ac00181b901a2008c25084a30926013c037808b063a27841fe873101fa0d24b14406f808e095c05c828300c6000c01580d10046124c0468fd10e6202ea027c1b905460b6a023c2570056000c02380370461011e12b81c480430f0c010402b8372)))) (q (q (ReplayFast.packedGroup 6 0x9348f9410d8066004404280a12cba31341c680b9018700cc1e3887707d20814104836301f2117c045849f2395021605080c3002202146288393021a31341fa8415002a00f400f80f9231504360428c51072604340eb8c4e821b030c0088c31100204a401980b901a6040e1a389a906a1034e1f481028187021462880d307860f8420580c281a70fe40428c51151a31341338393078e00cc05c8205041247ca042c0a1010a0fd40698015020f018c018c3c707660efc00481db16ee0cd401840d3878e0fd418b80c38206313a042c033078e02e4050875d0c0a30c41be83b3113228ac45e808507860fa41df4085989a099c04240af80420022042c033186202e4626820502ed01be019845f01f20a742b4404790ea200a01cc3c7028100ce1e38413007200cc0658047053200248af937705b202ba033c38b003d00de033806906d100ce1e3803307aa01bc01b83bf03ea0fe401fc83701da00fa019c3c707aa01bc031803903ea00cc01b9475010a0aec00483a9077e0fec0ed804710723d341868035231e147c0c480c303ca068a024c3c7009212a4069406f807200dc004815705660bfc5884039853201bc08380390115041e0ff8047006e1e84c468009239e47640ab84c320bd00e601c8037061901e61948078820b00cc15c41038786297200bc51d002d006e1fc801a81ff0fa416b40fd81fe05f2065c3f9019503d61f08ad081e70f0cbc7404387ea010a074c3d50b81039e01986c481a300dc0d440cf83ea0a32063c3e91a5502f61ea891c817700dc9b540b380661bba057c0370f69028e0198cf0813f00cc677409b81fe2ada04bc033054502461fc844c811f00cc37a408d80660a82042c3c707e24c6401980a30dba0e341b1808b07ae0f6c171804704d60cca041c3d50a8501fe1fa886a80f317ac0d8407387aa041a037d545001101b6b0b8c8880d70f1c1fa85d913b20e8a032c4210011014e07c8006809b00dc21c82f0809703fc43a851d019e0eba022d7dd1881010e00a886a807f042c8f780091e9a4ca47f383a104324ddc9034033806e0f1c184401fa8fa2b9c1b44017878e11740d9401587ea007c00a803301a20b14021809700d2005a01eca8d017500ce1fa801f002a00cc01dc2f300732c24004403389aa005400f83f50675005600a947d00110056231801f07ea005401383fd07660efc031800902be15d4a2e40278a1a09ba00fc01f13c2093c35583f5035900561fa80370029007e1fa93cf002a00dc00f8033004e1b541d193cf10ba0ebc1fa83fd002a0214203403387ea215c9e781e506461b9c4f0988d004e1b541d181eb078e51d412780390112106c28680330766128c24984a10bba090c1168515183a04fc60540398072116c286806e80730ecc21383be80670024a2381d88063057c2388008804b024c0488024805714741fc808904ce081423184511fa1008e1ea83e92c19004e23289888013008c00b8013001200ac9ca8031021617da018c03f14ee020a015c023002e004c004802b007e29dc13b402b802e042c235919a8047005c0858009013607bc0bc919a802f002404d801703de004c8ca83f7003b463c10e9188802f002404d8017232a07a48b640178026002404d801704c246240f49154802f002404d919f03d245e2009c01300122df404d801703d207bc8af9179046645b200bc013075200740048043012e01aca068b7d002e004c9ec800b0206008c29b89e1232a04a4015908b046607b2015d18f234e00ac89640238176466a00ec00900862df4009801d08c650ec29c918f13c2093c1588134803b0ecc00985390921005e00481e30012026c0f38b7d063e004e08580092b5a010c005809b16fa025c0dc801300d6005c231943b259a0f744f0824f025219dc8fc91d3227244349cc8197121a2404019962120564ecc849401780122df40858aad076a0024021809700d6014c04d81b9281a2df4085800b13c2005c2518063049e04a409191d3227240ac9cc8167013e243445583350062424a00bd0690aa6417a004c0090216008c00b86ab061a0ea41f9401780461aac004800b002e09fc10c801d2375005e355830d0d461a9c34f8fcf1fc63e3c7f382610f1a3ef429b8fe50cae210412b80168047008c01d80391f8900ee011803d1fb5008e004802323ce00ec29c979680730ea40234023804600e401dc03d006900e611b800b001214e41fa8a47026e422c9d781eb120d008e13183590012007629c84988013002400ac231007a005400e91e704a63f6a00ec21b041e3f3a00ac231007a0d4c7ea4009801202cc031800b074a15040268015049e04ec4f0827b07fa0d849c04015816600dc0318fd523fa47cc124808d0112474c05c95b5020a1e248fd8ff50a1a50d489c82550a9e03a48ff4009806e00241ef8581155a278412780e723fe215c02e40098016008c00e801500124b2200ac0150047474cc46854f006e0bc441f8fd500161604046885710ba47fc8fe87bb2576045c89c4015806e00540cc82f108960ff42c08857270100560058015003b04ec7e24015a876124c03187313119002e761801d218600dc00583c30046432c00a90bf0d320bc4c4683fd0356402a00ac01d2186002c1e180151ef209140a440158046432c00e90c30016012c00a4023803a430c0a4801d2186002c1e182790482) (q (ReplayFast.packedGroup 6 0x64017cc0d00660074000848101710066017815b006600640178ad70e1601146438379003a00040cf80b8808b00bc00e8001092a01da017c03301720074000802d003232140178c3f003a0004589848b183500be00c8c85003a0004170837506ba17a455c92110192253c4a887ed246e23d40a88115017a3c5c0088c05293604a464494750726002c0ea8075280a010cb1d831317161c02016d62d203d00661e380330092007405c883f00320fa41fc8205002212940168045191230fc1c68209005d0116019801907d202e400e80010e32407c4f782d4805f00cc0308372805b00cc00c80b907d208142c4801d107e00041cf895512a601444f888bd05d60b5442783710e165cda00cc04500221654017804d2c2e26ec01980b9003a00041cf89512472407c0248395191200b402787cd0066012400e80b900020e7c4a888f524720c5400c82d0805b00cc00e8ecd012e0a7c125874f006606e405c919723e207440f481dd040a44dc7e9910900ae06740168912809f00cc024801d017200041cf819512a223d491c82d1203e0c5408a85c31809013602280110b2a45ca017c04f008a00442ca883f005e039c06180452f7a0042017c0450022013c2ca8033078e20fc1b286ab07aa007400080b9077e3cd48fc804d0176114c38c871d0e2e1c3c213841723a60bac2418479005e026c1488a7b12ba18041f288a90a2e1fe44a385e0809f0f1c02280110b2a20fc1ca86410c6a18fc02786990d2a0f8c02c97bd00ca0cb42348ad723f202948fd406581a2046c0f581e50332277c1d64059806600744dd8b66809f00cc00e80450022165405c800113762d9c02791f90e3201b2027c033003a26ec5b3863f0c6a011400887d3006600742ca8049000202e461f8719091e00348f880b50d7e019c0274045878e007428e805900ca15f44188045078e016428e801d00ca15f4418808a80cb00cc1f5869908c6009a02cc05900ca022e01980490172007461f8315143e261400085e70e32006c2a683c101220ebc16691a080cb0f1c019801d00b2006c28e83d5263201942ee887b1e821dec0528f4680cb00cc00e883f000202e42ed808b00ca05a4052925105d6546427b8c88814b00cc00e845b000202e438c878903e23222032c033003a02e400092090e320194644408b80661c0c3bd405987aa011409983c7003a20fc000805900ef2c4c17540458066012405c814f0089014600e8b1300010126019807713c2012400e80b9000217a4908895100a2260c04883c10a9901260928033107e007400080b90e3a0bac385809b0091014600e808b000101260198051107e007400080b90e3a0bac38c870b00ee2784644804901170454109921080930f1c412882b10ee14741ea836d080e02443fa816d04160e4c0b781cb0092091a028c033003a000405c87190e160e5403b89e106ea2b5c64483d50a3a60749088ab912a2255405a88f512360b4408a84070fea01443a4966680a300cc1e3883f003a000405c871d05d60db438c870b00a206045244077811600cc1ba80b9014a02cc400801d0252165400092d905de0cc40b582a9033628644a7895308ce22f45e68077109902ce019801d017207dc00040a5806600741ba80b9000207dc0198129100216541ba80b901660e644a789531272268445e92d905de02945e694ef109a0aa4a3b86b50bf102ce1ba833125b2022e49e836a80ef1ad430a4051806630b400e80b9011a30140d786bf03260142033cbf70d16307a02fc0330a3a118c173403580ee00fa00ec01d28ea019a00ec033006a019c02f801d00ba5974045405f806a52fc1fd80ae803b00d400e803b80760dba01bc6350cd65a6a012c3c707260f0c20a88c1058252cc02f8025006e02cc9e5841880cf26ec033406f879a0f0c43a964b01ea058c398406780de3224069803300de02e400e8067190e0814133919b23e6023c061c1eb22e5019e00e808b01960044033809581f2093c8e9408b802a018c00e803080df01bc032c0332fba02e201fc3c700c900d61e38421003b02541fc83e9018603b429b803f0716007c0458033021600d4084801d232900fe1fa803e81db07ec04a40c380660f1c1f483f910ea0fd416082f7011614dc0a18160812b00cc1fa810d05d6044408b83f900220fa404a80b90186002410b811f01da040a061c03307f200441fa80c30171045e01983f900220fd403780b92c2e3224061c3930185044e770989882230fd4642810d05d601bc1fc80950022044438585eb07ea162410b8c3d06ea04a480198871cc21f3439a411199ba571c05a8a2311864b6c3458c2a821b00cc1e3806f07ea02e496a810d190e321443b83930e360fe41f480110582117c10480f90116127c0a191cc821b01bc01980b925aa0e7c4aa895313e222f401980b907f20fa4008820508be0d443ca87970fee1d5438d96811911021608f800880df00cc0508113021a31440428011022231343fd860301721d7493a8a2b145a4a5c45f83e90012047c0374113878e00cc050810d18a202140088111189a1fec05c8421049a1d741d84111878e021417483f5002203e4127800928fa474a042c02101960212086c085263200cc00880850142043405c965d071a313408983c308160444627411380660f1c1028209049a0d8c1154111878e00cc06982050412) (ReplayFast.packedGroup 6 0x4a5c47095c7029603442628d710ad22674406803a803b1fb400e401f822203dc68d88f311fa48dc51192470f9a00764f082bd032e02b4094839328ea057c1c4800b00fe0644185940516ea0c4200cc9e10c02003c00680a107ea05e40c2804d08ca00540ad8044802b17a4060886f021e23cc47c88fd1332261451185150912491c1e087cd0105003e0c3801e801b003400c802d02b6003c00a83f5020e0e2c579801c801f0d7401580d30186181458680d9018a1d540ae894f0fee012491b800f0146000c3ed8306801f03cc049800f00ce526c55589e0805b013c006801907ea05e401f8063002a007c0998030803300340ad80a1030a006406b808b007a5f740168041005e055412c8d5c805f59740b5802f1a2d01060288e5c805b00f4bee835d005a01040b88a8d01b65974a3a89e10eaa02743fb812906ea3c74be1894f12aa059c49c89f10f261e5438a870d00b6378a020d5fb01ee23d469f89512cba4844687403d809a00f408180cf01762a34579805701ca018201ec04d00b20964c02837906ea0554b2e806680330614006815b007a0104b2e801f0096013400c802f00cd006602683892cba00641bb837500da05a44ce870b2d59012e020800d030a056c01e801f0582057c06d804b014201441ae838901b61d54b2e83930bd648ec3858073110e5ab44ce40738bd60e74a6889510f9a23d403f88cd02a6045405a8b750b49016e09483812f850146152838680970e243aa965d07ea012c00c818f04fa01ec176404b86be2d2a020c185001a056c02397dd007a27841ae804b008204442f5860107ea028407d8b9d1ba62f641ce94d102521c2c38a870d129e25444aa988706da268447a923911c2246c05a81cf00e601e4092851519b605d403b814b039213143578569100e131a025c04b1cba17ac15e864f0f9a2b54a68404b80320ddc088864f1b59011e0269657022d00f65468af3007a013402383790031011e01780c8807b00f41ae922b008339740178df0807b0e7c1638950805f0dd400c402bacba2a341fa8415007e02245ef803d1fa90036006802f017a0de4015804b00320132015c0bd008202941bc835d00a2036405f894f12a248dc492975f15ae1fcc385802b044a05dc0fe80468097003401780bd008257dc05240418c0a0de404b80a10bd60594bc98119017202cc028836d0716085c1039529013e000c0c5402faca2003418280a511ea045c026802f01a6016c019c187006900be0858032801b00bc006804f006a0104019c3c3006501060278035092e003201ac3e907f2007a017c00d06ba48ac02789bb1d02034c0318009003e0fe400bc01700bd007e00489e128fa03e41a18094803b278400f8094801b0d74915800d1cb60064088848102760dd47408d5b1b5637bc1038046801b013c182800d003a39642f580351b160ddc06885c529a20104017403586da0e4c43b9251040e373c78e8951058e03aa00ec305001a21dc088813b003a49446d4400da432066400684811ab100ce0c18034805700cc02540278066009a000c001006600aa0cdc033088506662f28000828b0514000419785a600020c9c03305e1037e06f8000831f0b0c000401b8066006a0c6c03308a1062e019820c831300cc25941878066117a0c2c03308b5060e01982f682ff00cc1b2417d84ca00020bdc033076105e61e382e882ef00cc12e416f850e00020b6c18d000102c61e380b082d7069c00040898112000202ec03300b905a657580008103020400041638b1a00020b0c3c71481057e0198210813b02740004155806605520aec0330401052eb588000829309cc0004143961e00020a0d7e1000104fe1e382688277299c000413591760002092c0332c51048e7468000823b366c000411b9656000208cd2230001045eb9f800082275b2400041119ce20002087ce130001043670b80008213570c000410394060002080d5f5000103deb1c800081eb556c00040f1878e5622076c0331d5d039e01993de81c700cc9d440bf817e0002068c0e3000103060608000819713d400040c9806637aa061c0331cfd02f60198e7c817700cc56f40b98066379a059c0331b4502960198e7a812f00cc5e5408d82020002045c0330e9d021e078800080ef021c000407581ee0002036c0331acd019e0198de880cb00cc70c40618066345202cc0331aa9015e0198d5680a300cc6a9404f89d20002026c033050101260198da4808b00cc70d403b8962388a01ac0350075010e00080bf05ca5f74690402f800217ac4ac80b52432373c1ba921117b25344b6489510e161f3404388f50226335a00ec001164e37b200cd637000100460198b47000100161e08082800300cc00e80010142006400880b9000a26ec6274011814200cc1e380430032007400080b918a211940178c4f10de179c02280110c0201241c985b51332303428a83d514820db40754049806600740008019189e02e450b8ace808b00cc00e8001003200bc627846508b602e455f850307820454048402f803212540174043803202846288043092a0112021c3c7006602840218045003a106c1c980db28ea1a741088071274a0e24b1d8191011a2cb2021c033068226746758045040e10441c8801d10ee0fd4021950b00fe19cc9e0854880870d044ce8ceb008a043c0218341133a33acb5640458142))) (q (q (ReplayFast.packedGroup 5 0x23d4003816f12aa238405f817d07d200a406b801109aa023409e902a8023003c1cf895511c2001c05f817d07d2046c2ef8490800f000cb2f839f12a223d408080b70022001c2c481c504cd0046027800e800f001c1f483cd078645cc8c88b8f01cd001e0068003001e0e7c4a988bd11d625544bd8205011205140008007109a15744f0400f8022011c014800304ce0224007804d00e203040198014801f003c0318731044e00341fc805e802b09ac8118b571f8d0046001801504ce0224007800d00c60f5423183f90a3a0264008819b0926061c7e34011801a0fe428e8010802b00a402685e90182005400c88f9130a058c1e08091075e04543e689bb2e1a011200ac02907d22784300804d08ca06144dd801500890066087810d06f6011200bc00304da08141b991f28027109c7e7400d907e000a005c04d1c0e346c12d8108800b348c077804480070284006800500ca013c00580131c0a000c47c88e113e2005c01a800f079a034c00c8e1e802f0f0c0074003802e48dc050800d000a004c702800b13c201940278035001e0f0c1e680d31c3e102c0958e21054e000ca4d9275197a0ad46db40178142003400280131c0a002c032804f11b627b400b85eb1c3e00d400783c3079a00662058e210eba57dc021879505f6023200bc0a1001a00140098e05001603d469095f7001e034c70f40138142002c4f0800d000a01942f481110902387c69084951c42004c4c08baf0101004e3ae887108ca180491b898b133249d42ab80128017002c1f080a1001a001400b8b1f079a387c095806f000632f200bc51d07aa002c1f080a1001a0014032804f1c0a050c23281110902387c690814f02c238843ae81351aee0e3c1ea851d10ea02641b8809b01fa1d0c055813f2061002e050800d000a0194027800b0a3a118c01a8011831a009a005c00d01420014032800b00c6013c3988035090d002e03180050216005c0574005800a14d400580710751002e1c383f50142056c00d8121084a0f4c223842f088a2ab4035963b0322055c09880a9059204140a0400582b6006402780a113c21804006801d001e007c70384650902348c70385e9040627841fa87ed06da0af40cb8129000a004443b839302be0e241ab800b00fe0644157830316ea5d840b98cbe800b21c4a4d8a291306251c24485150009007e05083f5001a006400e800f009e11d41e6802b0786388c07f875d0fda015406a851f10b647ac8dc862d0cc622d4149401d803a034c007401d822217ac07b886f009e02844f086011a36003c00f88cd022a008c3f682bd0a2a078478b819707a632d4094801d145228ac5169239128e) (ReplayFast.packedGroup 4 0x260148001001e0e7c4a888f5022e48e41ae80090bd65dcc3e68003001a23d4466811507aa0fa416381e109221114223812f074a08a45bb4009a4563972000c003001a00140078001000e002c71180130012381c06583e9063205640ab875d08ca081c00881331b720df43fe813902da0f7c65f840d256a0db4a94927e8027002c00380010026003a004c0210786000c0068e2313c21fec027875d0011004e71180291c0e0c640c2875d0c0a119401c80dd144e0cbc091400b800e001400580210029002e1c9800501b651d434e815f001a0382000c003001a00140078001001a002c0098393000a0db400a815f01d500561f4851d003603a443b839306da0f5405880db28ea518c0788aa9059d004e001800f0222002c1f48e090eba181400882c71452525c93a82231b610046001800d13c216543fd817a8017034c0034009a3da03b48f74007801a000c0078005000309b413380170002000c0448267001a05fc34d805d011e00240098bdf00d24e849e781e707160c3c9e48344800b000c006800f000e001408880f70016034c1338001002e27840c9818900ba5a0419e8d24800b001c0078d23000a00a4001800d001e001c69180bf04da0814133808902fa000446f89e112f2014a002c08b01ae02fc07b80050015001e007839f12a2)) (q (ReplayFast.packedGroup 3 0x147c01b885b004a5a02005c003001a045400380090002003c1cf895111ea045c4a988bd11d6253c49c800500160db400a89e10b2a004466c819501be05243e695011ba10046001836d0b8606046e883750469002e001800d022a001c1f48001001e0e7c4a888f512a622f491c894f06ba17acafd88812ee60b1c3e689e103c21654005807b00ea04dc0438011109a47cc3fb80e3088a049c0f9401180061e2442092328017000c0078001073e254400385eb24725dcc3e681e1058e27842ca835d110200244a988bd11d604b408f800b0f1e5c0c089400b800621342ae84488013000c000839f12a623ac00480850289) (ReplayFast.packedGroup 2 0x5089bb000e00a400089e1000e002400a80048003000c000835d001e0e7c4a888f5001605440a688cd000e002408b895311d6253c4c580050a9e1654b75811d028e01ec03a8087001a374466c80a705be3632006c2c106cd002e00383e90012001408a800b07860f34b2a840f018e01f40f08b3f019a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41630 : (runProg 6 (evenMask 217) (s41630,get4 s41630 0) p41630).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h39 h64 h72 h76 h78 h79 h80 h90 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u26 := (R u90 Z1307 90)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s41630 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3009,Z6955,(R u1 Z5 1)⟩,⟨(R u29 Z1056 29),Z3849,Z7833,(R u29 Z1056 29)⟩,⟨Z1820,(R Z4795 u72 72),Z1820,Z1820⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5719,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R u12 Z152 12),(R Z3182 u64 64),(R (R (R Z7237 u24 24) u64 64) u128 128),(R u12 Z152 12)⟩,⟨Z1198,(R Z4044 u72 72),Z1198,Z1198⟩,⟨Z1940,(R Z4899 u72 72),Z1940,Z1940⟩,⟨(R u49 Z2576 49),Z5872,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3489,Z7537,(R (R Z379 u16 16) u24 24)⟩,⟨Z1396,Z4406,Z1396,Z1396⟩,⟨Z2067,Z5426,Z2067,Z2067⟩,⟨(R u113 Z2714 113),(R (R (R Z6531 u28 28) u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u90 Z920 90),Z3671,(R (R (R Z7686 u24 24) u64 64) u128 128),(R u90 Z920 90)⟩,⟨(R u93 Z1580 93),Z4597,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2238,Z5548,Z2238,Z2238⟩,⟨(R Z2837 u103 103),Z6801,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3034,(R (R Z7008 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R Z1117 u24 24),Z3878,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1836,(R Z4816 u72 72),Z1836,Z1836⟩,⟨(R u80 Z2468 80),Z5751,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R u1 Z200 1),(R Z3260 u128 128),(R (R Z7319 u64 64) u128 128),(R u1 Z200 1)⟩,⟨(R Z1252 u72 72),Z4293,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z1962,Z5337,Z1962,Z1962⟩,⟨(R u113 Z2614 113),Z6036,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u12 Z515 12),Z3524,(R Z7578 u28 28),(R u12 Z515 12)⟩,⟨Z1446,Z4491,Z1446,Z1446⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5461,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2752,Z6604,Z2752,Z2752⟩⟩,⟨⟨Z960,Z3716,(R (R (R Z7726 u28 28) u64 64) u128 128),Z960⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z4619,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u106 Z2269 106),Z5580,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z2873,(R (R (R Z6828 u24 24) u64 64) u128 128),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3054,Z7086,(R u65 Z64 65)⟩,⟨Z1143,(R Z3995 u72 72),Z1143,Z1143⟩,⟨Z1854,(R Z4848 u72 72),Z1854,Z1854⟩,⟨(R u113 Z2512 113),Z5786,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3337,Z7370,(R u14 Z262 14)⟩,⟨(R u90 Z1343 90),Z4327,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u39 Z1986 39),Z5372,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨Z2647,Z6280,Z2647,Z2647⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z3578,(R (R Z7634 u24 24) u28 28),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z4518,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u106 Z2182 106),Z5494,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2777,(R (R Z6688 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨Z1005,Z3760,(R (R Z7753 u64 64) u128 128),Z1005⟩,⟨Z1712,Z4696,Z1712,Z1712⟩,⟨(R u45 Z2303 45),Z5668,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u49 Z2907 49),Z6849,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3099 u128 128),Z7145,(R u1 Z102 1)⟩,⟨Z1174,(R Z4016 u72 72),Z1174,Z1174⟩,⟨Z1870,(R Z4870 u72 72),Z1870,Z1870⟩,⟨(R u49 Z2529 49),Z5855,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u39 Z307 39),Z3395,(R (R Z7501 u24 24) u28 28),(R u39 Z307 39)⟩,⟨Z1360,Z4358,Z1360,Z1360⟩,⟨(R u39 Z2036 39),Z5405,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2669,(R (R Z6452 u24 24) u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z3635,(R Z7660 u24 24),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z4555,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2211,Z5523,Z2211,Z2211⟩,⟨(R u39 Z2797 39),Z6742,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z1028,Z3810,Z7798,Z1028⟩,⟨(R u39 Z1770 39),Z4722,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u45 Z2331 45),Z5699,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u106 (R u90 Z2982 90) 106),(R (R Z6877 u64 64) u128 128),(R u106 (R u90 Z2982 90) 106),(R u106 (R u90 Z2982 90) 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3016,(R Z6973 u24 24),(R u65 Z19 65)⟩,⟨(R u93 Z1076 93),Z3859,(R (R Z7845 u64 64) u128 128),(R u93 Z1076 93)⟩,⟨Z1824,(R Z4799 u72 72),Z1824,Z1824⟩,⟨(R u109 Z2411 109),Z5724,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u12 Z159 12),(R Z3207 u128 128),(R (R (R Z7247 u28 28) u64 64) u128 128),(R u12 Z159 12)⟩,⟨Z1229,Z4254,Z1229,Z1229⟩,⟨Z1946,(R Z4903 u72 72),Z1946,Z1946⟩,⟨(R u49 Z2586 49),(R Z5984 u24 24),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3496,Z7547,(R u1 Z415 1)⟩,⟨Z1405,Z4416,Z1405,Z1405⟩,⟨(R Z2077 u103 103),Z5430,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2731,Z6548,Z2731,Z2731⟩⟩,⟨⟨(R u90 Z926 90),Z3679,(R (R (R Z7696 u28 28) u64 64) u128 128),(R u90 Z926 90)⟩,⟨(R u93 Z1590 93),Z4604,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2242,Z5554,Z2242,Z2242⟩,⟨Z2841,Z6810,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3041,Z7017,(R u1 Z36 1)⟩,⟨Z1122,Z3882,Z1122,Z1122⟩,⟨Z1841,(R Z4822 u72 72),Z1841,Z1841⟩,⟨(R u80 Z2479 80),Z5758,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R u65 Z226 65),Z3318,(R Z7333 u24 24),(R u65 Z226 65)⟩,⟨(R u29 Z1267 29),Z4298,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1968,Z5354,Z1968,Z1968⟩,⟨Z2626,Z6072,Z2626,Z2626⟩⟩,⟨⟨(R u12 Z522 12),Z3536,(R Z7583 u28 28),(R u12 Z522 12)⟩,⟨(R u90 Z1454 90),Z4499,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u106 Z2165 106),Z5467,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2762,Z6620,Z2762,Z2762⟩⟩,⟨⟨Z971,Z3722,(R (R (R Z7732 u28 28) u64 64) u128 128),Z971⟩,⟨(R u80 Z1646 80),Z4679,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2274,Z5584,Z2274,Z2274⟩,⟨Z2882,(R Z6832 u28 28),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3074 u28 28) u64 64),Z7092,(R u65 Z68 65)⟩,⟨Z1147,(R Z4003 u72 72),Z1147,Z1147⟩,⟨Z1858,(R Z4854 u72 72),Z1858,Z1858⟩,⟨(R u113 Z2516 113),Z5804,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3357,Z7383,(R u14 Z267 14)⟩,⟨(R u90 Z1347 90),Z4333,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u39 Z1998 39),Z5378,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2651,Z6368,Z2651,Z2651⟩⟩,⟨⟨(R u14 Z688 14),Z3595,(R (R Z7638 u24 24) u28 28),(R u14 Z688 14)⟩,⟨(R u93 Z1488 93),Z4531,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u106 Z2186 106),Z5498,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2781,(R (R Z6708 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z3764,Z7769,(R (R Z1015 u24 24) u28 28)⟩,⟨(R Z1736 u42 42),Z4708,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u109 Z2313 109),Z5674,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u113 Z2934 113),Z6857,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3103 u128 128),(R (R Z7157 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1179,(R Z4030 u72 72),Z1179,Z1179⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z4874 u72 72),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2549 113),Z5859,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z321 u15 15),Z3433,(R (R (R Z7511 u24 24) u64 64) u128 128),(R Z321 u15 15)⟩,⟨(R Z1381 u28 28),Z4365,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u39 Z2040 39),Z5409,(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨Z2673,(R Z6472 u24 24),Z2673,Z2673⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3642,(R Z7664 u24 24),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1528 93),Z4568,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2215,Z5529,Z2215,Z2215⟩,⟨(R u39 Z2806 39),Z6756,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨Z1032,Z3817,(R (R Z7811 u64 64) u128 128),Z1032⟩,⟨Z1789,Z4727,Z1789,Z1789⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5703,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u106 Z2986 106),Z6887,(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3023,(R Z6977 u24 24),(R u65 Z23 65)⟩,⟨(R u93 Z1088 93),Z3864,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1828,(R Z4804 u72 72),Z1828,Z1828⟩,⟨(R u109 (R u79 Z2424 79) 109),Z5742,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩⟩,⟨⟨Z177,Z3228,Z7273,Z177⟩,⟨Z1236,Z4266,Z1236,Z1236⟩,⟨Z1950,Z5322,Z1950,Z1950⟩,⟨(R u49 Z2590 49),Z6000,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3503,Z7553,(R u65 Z447 65)⟩,⟨Z1409,Z4471,Z1409,Z1409⟩,⟨(R (R Z2081 u72 72) u103 103),Z5448,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2742,(R (R Z6567 u64 64) u128 128),Z2742,Z2742⟩⟩,⟨⟨Z936,Z3688,(R Z7705 u28 28),Z936⟩,⟨(R u93 Z1594 93),Z4610,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2250,Z5572,Z2250,Z2250⟩,⟨(R Z2861 u64 64),(R (R Z6818 u24 24) u28 28),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3045,(R (R Z7033 u64 64) u128 128),(R u1 Z40 1)⟩,⟨Z1128,Z3886,Z1128,Z1128⟩,⟨Z1846,(R Z4838 u72 72),Z1846,Z1846⟩,⟨(R u49 Z2502 49),Z5776,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3323,(R (R (R Z7342 u24 24) u64 64) u128 128),(R u65 Z239 65)⟩,⟨(R u93 (R u90 Z1287 90) 93),Z4310,(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨Z1973,Z5362,Z1973,Z1973⟩,⟨Z2636,(R Z6124 u24 24),Z2636,Z2636⟩⟩,⟨⟨(R u79 Z556 79),Z3543,(R (R Z7604 u64 64) u128 128),(R u79 Z556 79)⟩,⟨(R u29 Z1469 29),Z4504,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u106 Z2172 106),Z5471,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2769,Z6636,Z2769,Z2769⟩⟩,⟨⟨Z984,Z3735,(R (R Z7740 u64 64) u128 128),Z984⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4686,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u106 Z2282 106),Z5654,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z2889,(R (R (R Z6838 u28 28) u64 64) u128 128),Z2889,Z2889⟩⟩⟩,⟨⟨⟨Z87,Z3080,Z7101,Z87⟩,⟨Z1164,(R Z4008 u72 72),Z1164,Z1164⟩,⟨Z1862,(R Z4858 u72 72),Z1862,Z1862⟩,⟨(R u113 Z2521 113),Z5809,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3375,(R (R Z7396 u64 64) u128 128),(R (R Z294 u72 72) u78 78)⟩,⟨(R u90 Z1352 90),Z4345,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u39 Z2002 39),Z5384,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2661,Z6412,Z2661,Z2661⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z3615,(R Z7645 u24 24),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1493 93),Z4539,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2197,Z5502,Z2197,Z2197⟩,⟨Z2785,Z6722,Z2785,Z2785⟩⟩,⟨⟨Z1020,Z3773,Z7776,Z1020⟩,⟨Z1751,Z4712,Z1751,Z1751⟩,⟨(R u109 Z2318 109),Z5678,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2957,Z6863,Z2957,Z2957⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u45 (R u29 Z3121 29) 45),(R Z7176 u24 24),(R u65 Z126 65)⟩,⟨Z1184,(R Z4034 u72 72),Z1184,Z1184⟩,⟨(R u109 Z1917 109),(R Z4891 u72 72),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2553 113),Z5863,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z354,Z3439,Z7522,Z354⟩,⟨(R Z1385 u28 28),Z4378,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2044,Z5413,Z2044,Z2044⟩,⟨Z2677,(R Z6488 u24 24),Z2677,Z2677⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3649,(R Z7668 u24 24),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1535 93),Z4579,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2225,Z5533,Z2225,Z2225⟩,⟨Z2818,Z6771,Z2818,Z2818⟩⟩,⟨⟨Z1036,Z3829,Z7818,Z1036⟩,⟨Z1811,Z4732,Z1811,Z1811⟩,⟨(R u109 Z2358 109),Z5707,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u90 Z2990 90),Z6894,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3030,(R (R (R Z6991 u28 28) u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1102,Z3874,Z1102,Z1102⟩,⟨Z1832,(R Z4810 u72 72),Z1832,Z1832⟩,⟨(R (R Z2458 u16 16) u64 64),Z5747,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z191 u76 76),(R Z3235 u64 64),(R Z7308 u24 24),(R Z191 u76 76)⟩,⟨Z1245,Z4277,Z1245,Z1245⟩,⟨Z1956,Z5328,Z1956,Z1956⟩,⟨(R u113 Z2604 113),Z6016,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z3510,(R Z7568 u24 24),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u90 Z1440 90),Z4479,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u45 Z2096 45),Z5454,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2748,Z6580,Z2748,Z2748⟩⟩,⟨⟨Z953,Z3697,(R Z7716 u28 28),Z953⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z4615,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u12 Z2260 12),Z5576,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2867,(R Z6822 u24 24),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3049,(R (R Z7067 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1137,(R Z3990 u72 72),Z1137,Z1137⟩,⟨Z1850,(R Z4844 u72 72),Z1850,Z1850⟩,⟨(R u113 Z2508 113),Z5782,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3328,(R Z7351 u28 28),(R u14 Z255 14)⟩,⟨(R u90 Z1336 90),Z4322,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u39 Z1980 39),Z5368,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z2642,Z6216,Z2642,Z2642⟩⟩,⟨⟨(R u12 Z569 12),Z3572,(R (R Z7617 u64 64) u128 128),(R u12 Z569 12)⟩,⟨(R u29 Z1474 29),Z4510,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u106 Z2177 106),Z5477,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2773,Z6656,Z2773,Z2773⟩⟩,⟨⟨Z989,Z3741,Z7744,Z989⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4690,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2298 45),Z5661,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2893,Z6842,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3088,(R (R (R Z7117 u24 24) u64 64) u128 128),(R u1 Z92 1)⟩,⟨(R Z1170 u24 24),(R Z4012 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1866,(R Z4864 u72 72),Z1866,Z1866⟩,⟨(R u49 Z2525 49),Z5814,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3385,Z7492,(R Z298 u78 78)⟩,⟨(R u90 Z1356 90),Z4350,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u39 Z2032 39),Z5388,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2665,Z6436,Z2665,Z2665⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z3619,(R Z7653 u24 24),(R u80 (R u79 Z756 79) 80)⟩,⟨Z1500,Z4547,Z1500,Z1500⟩,⟨Z2204,Z5506,Z2204,Z2204⟩,⟨Z2792,(R (R Z6730 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨Z1024,Z3795,(R (R Z7793 u64 64) u128 128),Z1024⟩,⟨(R u106 Z1756 106),Z4716,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u109 Z2323 109),Z5695,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z2972 u26 26) u42 42),Z6872,(R (R Z2972 u26 26) u42 42),(R (R Z2972 u26 26) u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u109 (R u93 Z3150 93) 109),Z7211,(R u65 Z130 65)⟩,⟨Z1193,(R Z4039 u72 72),Z1193,Z1193⟩,⟨Z1930,(R Z4895 u72 72),Z1930,Z1930⟩,⟨(R u113 Z2557 113),Z5868,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3455,Z7533,(R (R Z374 u16 16) u24 24)⟩,⟨Z1392,Z4397,Z1392,Z1392⟩,⟨Z2048,Z5419,Z2048,Z2048⟩,⟨(R u49 Z2682 49),(R Z6508 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z905 u26 26),Z3654,(R (R (R Z7677 u24 24) u64 64) u128 128),(R Z905 u26 26)⟩,⟨(R u29 Z1557 29),Z4584,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2233,Z5540,Z2233,Z2233⟩,⟨Z2831,(R (R Z6778 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨Z1040,Z3843,(R (R Z7826 u64 64) u128 128),Z1040⟩,⟨Z1815,(R Z4789 u72 72),Z1815,Z1815⟩,⟨Z2382,Z5713,Z2382,Z2382⟩,⟨Z3002,(R (R Z6931 u64 64) u128 128),Z3002,Z3002⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3011,(R Z6959 u24 24),(R u1 Z11 1)⟩,⟨(R u29 Z1057 29),Z3854,Z7834,(R u29 Z1057 29)⟩,⟨Z1821,(R Z4796 u72 72),Z1821,Z1821⟩,⟨(R u45 Z2394 45),Z5721,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u12 Z156 12),Z3183,(R Z7240 u28 28),(R u12 Z156 12)⟩,⟨Z1199,(R Z4046 u72 72),Z1199,Z1199⟩,⟨Z1941,(R Z4900 u72 72),Z1941,Z1941⟩,⟨(R u49 Z2577 49),Z5960,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z406,Z3491,(R (R Z7538 u64 64) u128 128),Z406⟩,⟨Z1400,Z4408,Z1400,Z1400⟩,⟨Z2068,Z5427,Z2068,Z2068⟩,⟨(R u113 Z2719 113),(R (R (R Z6532 u28 28) u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z921,Z3672,(R (R (R Z7687 u24 24) u64 64) u128 128),Z921⟩,⟨(R u93 Z1581 93),Z4598,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2239,Z5549,Z2239,Z2239⟩,⟨(R Z2838 u103 103),(R (R Z6805 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3035,Z7009,(R u65 Z32 65)⟩,⟨(R Z1118 u24 24),Z3879,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1837,(R Z4817 u72 72),Z1837,Z1837⟩,⟨(R u80 Z2470 80),Z5752,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3261 u128 128),(R Z7321 u28 28),(R u1 Z201 1)⟩,⟨(R Z1253 u72 72),Z4294,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z1963,Z5338,Z1963,Z1963⟩,⟨(R u113 Z2615 113),(R Z6056 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u12 Z516 12),Z3527,(R Z7580 u28 28),(R u12 Z516 12)⟩,⟨Z1448,Z4492,Z1448,Z1448⟩,⟨(R u109 Z2121 109),Z5462,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2754,Z6608,Z2754,Z2754⟩⟩,⟨⟨Z962,Z3718,(R Z7728 u28 28),Z962⟩,⟨(R u80 Z1638 80),Z4620,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u106 Z2270 106),Z5581,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z2876,(R Z6829 u28 28),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3055,Z7088,(R u65 Z65 65)⟩,⟨Z1144,(R Z3996 u72 72),Z1144,Z1144⟩,⟨Z1855,(R Z4849 u72 72),Z1855,Z1855⟩,⟨(R u113 Z2513 113),Z5787,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z263,Z3339,(R (R Z7376 u64 64) u128 128),Z263⟩,⟨(R u90 Z1344 90),Z4329,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u39 Z1987 39),Z5373,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2648,(R (R Z6292 u64 64) u128 128),Z2648,Z2648⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z3579,(R (R Z7635 u24 24) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1484 93),Z4519,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u106 Z2183 106),Z5495,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2778,Z6692,Z2778,Z2778⟩⟩,⟨⟨(R (R Z1010 u24 24) u28 28),Z3761,Z7754,(R (R Z1010 u24 24) u28 28)⟩,⟨(R Z1733 u42 42),Z4702,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u45 Z2304 45),Z5669,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u113 Z2921 113),Z6850,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3100 u128 128),Z7150,(R u1 Z103 1)⟩,⟨Z1175,(R Z4025 u72 72),Z1175,Z1175⟩,⟨Z1871,(R Z4871 u72 72),Z1871,Z1871⟩,⟨(R u49 Z2530 49),Z5856,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u39 Z310 39),Z3397,(R Z7503 u24 24),(R u39 Z310 39)⟩,⟨Z1374,Z4359,Z1374,Z1374⟩,⟨(R u39 Z2037 39),Z5406,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2670,(R Z6460 u24 24),Z2670,Z2670⟩⟩,⟨⟨Z830,Z3637,(R Z7661 u24 24),Z830⟩,⟨(R u29 Z1509 29),Z4556,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2212,Z5526,Z2212,Z2212⟩,⟨(R u39 Z2801 39),Z6743,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z1029,Z3811,(R (R Z7802 u64 64) u128 128),Z1029⟩,⟨(R u39 Z1772 39),Z4723,(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u45 Z2332 45),Z5700,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2983,(R (R Z6880 u64 64) u128 128),Z2983,Z2983⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3017,(R Z6974 u24 24),(R u65 Z20 65)⟩,⟨(R u93 Z1077 93),Z3860,(R (R Z7848 u64 64) u128 128),(R u93 Z1077 93)⟩,⟨Z1825,(R Z4801 u72 72),Z1825,Z1825⟩,⟨(R u109 (R u79 Z2412 79) 109),Z5739,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩⟩,⟨⟨Z160,(R Z3208 u128 128),(R (R Z7264 u64 64) u128 128),Z160⟩,⟨Z1231,Z4255,Z1231,Z1231⟩,⟨Z1947,Z5317,Z1947,Z1947⟩,⟨(R u49 Z2587 49),(R Z5988 u28 28),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3498,Z7548,(R u1 Z421 1)⟩,⟨Z1406,Z4418,Z1406,Z1406⟩,⟨(R (R Z2078 u72 72) u103 103),Z5443,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2734,Z6552,Z2734,Z2734⟩⟩,⟨⟨(R u90 Z927 90),Z3680,(R Z7698 u28 28),(R u90 Z927 90)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z4606,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨Z2247,Z5556,Z2247,Z2247⟩,⟨Z2843,Z6811,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3042,(R (R Z7021 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z1124,Z3883,Z1124,Z1124⟩,⟨Z1843,(R Z4823 u72 72),Z1843,Z1843⟩,⟨(R Z2482 u128 128),Z5759,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u65 Z227 65),Z3319,(R Z7335 u24 24),(R u65 Z227 65)⟩,⟨(R Z1278 u26 26),Z4303,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z1969,Z5357,Z1969,Z1969⟩,⟨Z2628,Z6084,Z2628,Z2628⟩⟩,⟨⟨(R u79 Z550 79),Z3538,(R Z7584 u28 28),(R u79 Z550 79)⟩,⟨Z1457,Z4500,Z1457,Z1457⟩,⟨(R u106 Z2166 106),Z5468,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2763,Z6624,Z2763,Z2763⟩⟩,⟨⟨Z979,Z3724,Z7733,Z979⟩,⟨(R u80 Z1649 80),Z4682,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2276,Z5585,Z2276,Z2276⟩,⟨Z2885,(R Z6833 u28 28),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3075 u28 28) u64 64),Z7093,(R u65 Z69 65)⟩,⟨Z1148,(R Z4004 u72 72),Z1148,Z1148⟩,⟨Z1859,(R Z4855 u72 72),Z1859,Z1859⟩,⟨(R u113 Z2517 113),Z5805,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z270,Z3359,(R (R Z7387 u64 64) u128 128),Z270⟩,⟨(R u90 Z1348 90),Z4334,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u39 Z1999 39),Z5379,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2652,(R (R Z6400 u64 64) u128 128),Z2652,Z2652⟩⟩,⟨⟨(R u14 Z689 14),Z3596,(R (R (R (R Z7642 u24 24) u28 28) u64 64) u128 128),(R u14 Z689 14)⟩,⟨(R u93 Z1489 93),Z4532,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u106 Z2187 106),Z5499,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2782,(R (R Z6712 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨Z1016,Z3765,Z7770,Z1016⟩,⟨(R Z1737 u42 42),Z4709,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u109 Z2314 109),Z5675,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2942,Z6858,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3104 u128 128),Z7158,(R u65 Z117 65)⟩,⟨Z1180,(R Z4031 u72 72),Z1180,Z1180⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z4875 u72 72),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2550 113),Z5860,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3434,(R Z7513 u28 28),(R u79 Z340 79)⟩,⟨(R Z1382 u28 28),Z4366,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2041,Z5410,Z2041,Z2041⟩,⟨Z2674,(R Z6476 u24 24),Z2674,Z2674⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3644,(R Z7665 u24 24),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1530 93),Z4572,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2218,Z5530,Z2218,Z2218⟩,⟨(R u39 Z2807 39),Z6759,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z1033,Z3823,Z7812,Z1033⟩,⟨Z1799,Z4728,Z1799,Z1799⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5704,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u90 Z2987 90),(R Z6889 u24 24),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3026,(R Z6980 u24 24),(R u65 Z24 65)⟩,⟨Z1091,Z3866,Z1091,Z1091⟩,⟨Z1829,(R Z4807 u72 72),Z1829,Z1829⟩,⟨Z2435,Z5744,Z2435,Z2435⟩⟩,⟨⟨Z183,(R Z3232 u64 64),(R (R Z7277 u64 64) u128 128),Z183⟩,⟨Z1238,Z4270,Z1238,Z1238⟩,⟨Z1951,Z5324,Z1951,Z1951⟩,⟨(R u49 Z2591 49),Z6004,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z455 u77 77),Z3505,(R (R Z7556 u64 64) u128 128),(R Z455 u77 77)⟩,⟨Z1410,Z4472,Z1410,Z1410⟩,⟨(R Z2082 u72 72),Z5449,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2743,(R (R Z6568 u64 64) u128 128),Z2743,Z2743⟩⟩,⟨⟨Z941,Z3690,(R Z7706 u28 28),Z941⟩,⟨(R u93 (R u79 Z1595 79) 93),Z4611,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u12 Z2251 12),Z5573,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6819 u24 24),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3046,(R (R Z7036 u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1133,Z3938,Z1133,Z1133⟩,⟨Z1847,(R Z4839 u72 72),Z1847,Z1847⟩,⟨(R u49 Z2505 49),Z5777,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3325,(R Z7344 u28 28),(R Z244 u77 77)⟩,⟨(R u93 Z1292 93),Z4311,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1974,Z5363,Z1974,Z1974⟩,⟨Z2637,(R (R Z6168 u64 64) u128 128),Z2637,Z2637⟩⟩,⟨⟨(R u79 Z557 79),Z3559,Z7606,(R u79 Z557 79)⟩,⟨(R u29 Z1470 29),Z4506,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u106 Z2174 106),Z5472,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2770,Z6640,Z2770,Z2770⟩⟩,⟨⟨Z985,Z3737,Z7741,Z985⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4687,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2285,Z5657,Z2285,Z2285⟩,⟨(R Z2890 u128 128),Z6839,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3082,(R Z7110 u24 24),Z88⟩,⟨Z1165,(R Z4009 u72 72),Z1165,Z1165⟩,⟨Z1863,(R Z4859 u72 72),Z1863,Z1863⟩,⟨Z2522,Z5811,Z2522,Z2522⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3378,(R (R Z7397 u64 64) u128 128),(R (R Z295 u72 72) u78 78)⟩,⟨(R u90 Z1353 90),Z4346,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u39 Z2003 39),Z5385,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2662,Z6416,Z2662,Z2662⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z3616,(R Z7646 u24 24),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1495 93),Z4542,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2198,Z5503,Z2198,Z2198⟩,⟨Z2786,Z6723,Z2786,Z2786⟩⟩,⟨⟨Z1021,Z3774,(R (R Z7781 u64 64) u128 128),Z1021⟩,⟨(R u106 Z1752 106),Z4713,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u109 Z2319 109),Z5679,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z2969 u26 26) u42 42),Z6864,(R (R Z2969 u26 26) u42 42),(R (R Z2969 u26 26) u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u45 (R u29 Z3125 29) 45),Z7180,(R u65 Z127 65)⟩,⟨Z1186,(R Z4035 u72 72),Z1186,Z1186⟩,⟨(R Z1920 u103 103),(R Z4892 u72 72),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2554 113),Z5864,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z357,Z3451,Z7524,Z357⟩,⟨Z1388,Z4383,Z1388,Z1388⟩,⟨Z2045,Z5414,Z2045,Z2045⟩,⟨Z2678,(R (R (R Z6492 u24 24) u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3651,(R (R (R Z7672 u24 24) u64 64) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1553,Z4580,Z1553,Z1553⟩,⟨Z2229,Z5536,Z2229,Z2229⟩,⟨Z2820,Z6773,Z2820,Z2820⟩⟩,⟨⟨Z1037,Z3830,(R (R Z7822 u64 64) u128 128),Z1037⟩,⟨(R Z1812 u103 103),(R Z4784 u72 72),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5708,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R u106 (R u90 Z2991 90) 106),(R (R Z6900 u64 64) u128 128),(R u106 (R u90 Z2991 90) 106),(R u106 (R u90 Z2991 90) 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3031,Z6994,(R u65 Z28 65)⟩,⟨Z1105,Z3875,Z1105,Z1105⟩,⟨Z1833,(R Z4811 u72 72),Z1833,Z1833⟩,⟨(R (R Z2459 u16 16) u64 64),Z5748,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3237,(R Z7309 u28 28),(R (R Z192 u72 72) u76 76)⟩,⟨(R Z1248 u72 72),Z4280,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z1957,Z5330,Z1957,Z1957⟩,⟨(R u113 Z2605 113),Z6020,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z3512,(R Z7570 u24 24),(R u106 (R u90 Z495 90) 106)⟩,⟨(R u90 Z1441 90),Z4480,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R Z2107 u42 42),Z5455,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2749,Z6584,Z2749,Z2749⟩⟩,⟨⟨Z954,Z3703,(R (R (R Z7717 u28 28) u64 64) u128 128),Z954⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z4616,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u12 Z2261 12),Z5577,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2869,(R Z6823 u24 24),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3050,Z7082,(R u1 Z45 1)⟩,⟨Z1139,(R Z3991 u72 72),Z1139,Z1139⟩,⟨Z1851,(R Z4845 u72 72),Z1851,Z1851⟩,⟨(R u113 Z2509 113),Z5783,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3331,(R (R (R Z7352 u28 28) u64 64) u128 128),(R u14 Z256 14)⟩,⟨(R u90 Z1337 90),Z4323,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u39 Z1981 39),Z5369,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2644,(R (R Z6232 u64 64) u128 128),Z2644,Z2644⟩⟩,⟨⟨(R u12 Z574 12),Z3574,Z7618,(R u12 Z574 12)⟩,⟨(R u29 Z1476 29),Z4511,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u106 Z2178 106),Z5478,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2774,(R (R Z6672 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨Z992,Z3756,(R (R Z7747 u64 64) u128 128),Z992⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4691,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2299 45),Z5663,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u49 Z2895 49),Z6843,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3092,(R (R (R Z7127 u28 28) u64 64) u128 128),(R u1 Z99 1)⟩,⟨(R Z1171 u24 24),(R Z4013 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1867,(R Z4865 u72 72),Z1867,Z1867⟩,⟨(R u49 Z2526 49),Z5815,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3392,Z7494,(R (R Z299 u72 72) u78 78)⟩,⟨(R u90 Z1357 90),Z4351,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u39 Z2033 39),Z5389,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2666,Z6440,Z2666,Z2666⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z3620,(R Z7654 u24 24),(R u80 (R u79 Z759 79) 80)⟩,⟨(R u29 Z1502 29),Z4550,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2205,Z5507,Z2205,Z2205⟩,⟨Z2794,Z6734,Z2794,Z2794⟩⟩,⟨⟨Z1025,Z3799,(R (R Z7795 u64 64) u128 128),Z1025⟩,⟨(R u106 Z1758 106),Z4718,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u109 Z2325 109),Z5696,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u106 Z2975 106),(R (R Z6873 u64 64) u128 128),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩⟩,⟨⟨⟨Z141,(R u109 (R u93 Z3151 93) 109),(R Z7215 u24 24),Z141⟩,⟨Z1195,(R Z4041 u72 72),Z1195,Z1195⟩,⟨Z1935,(R Z4896 u72 72),Z1935,Z1935⟩,⟨(R u113 Z2558 113),Z5869,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3456,Z7534,(R Z375 u16 16)⟩,⟨Z1393,Z4399,Z1393,Z1393⟩,⟨Z2049,Z5421,Z2049,Z2049⟩,⟨Z2705,(R Z6516 u28 28),Z2705,Z2705⟩⟩,⟨⟨Z906,Z3656,(R Z7678 u24 24),Z906⟩,⟨(R u29 Z1564 29),Z4585,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2235,Z5542,Z2235,Z2235⟩,⟨(R Z2834 u103 103),(R Z6794 u24 24),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z1041,Z3845,(R (R Z7829 u64 64) u128 128),Z1041⟩,⟨(R Z1817 u103 103),(R Z4790 u72 72),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u45 Z2383 45),Z5714,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3005,(R Z6947 u24 24),Z3005,Z3005⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3012,(R Z6960 u28 28),(R u1 Z14 1)⟩,⟨Z1065,Z3855,(R (R Z7841 u64 64) u128 128),Z1065⟩,⟨Z1822,(R Z4797 u72 72),Z1822,Z1822⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5722,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z157,(R Z3205 u128 128),(R Z7241 u28 28),Z157⟩,⟨Z1200,(R Z4047 u72 72),Z1200,Z1200⟩,⟨Z1943,(R Z4901 u72 72),Z1943,Z1943⟩,⟨(R u49 Z2578 49),Z5968,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3493,(R (R Z7545 u64 64) u128 128),(R u1 Z408 1)⟩,⟨Z1401,Z4411,Z1401,Z1401⟩,⟨Z2070,Z5428,Z2070,Z2070⟩,⟨(R u113 Z2720 113),Z6536,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u90 Z923 90),Z3675,(R Z7689 u28 28),(R u90 Z923 90)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z4599,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨Z2240,Z5550,Z2240,Z2240⟩,⟨(R Z2839 u103 103),(R Z6806 u24 24),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3037,Z7010,(R u65 Z34 65)⟩,⟨(R Z1119 u24 24),Z3880,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1838,(R Z4820 u72 72),Z1838,Z1838⟩,⟨(R u80 Z2474 80),Z5755,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R Z218 u13 13),Z3263,Z7330,(R Z218 u13 13)⟩,⟨Z1254,Z4295,Z1254,Z1254⟩,⟨Z1966,Z5339,Z1966,Z1966⟩,⟨(R u113 Z2616 113),(R Z6060 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u12 Z520 12),Z3528,(R Z7581 u28 28),(R u12 Z520 12)⟩,⟨(R u90 Z1450 90),Z4494,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u109 Z2122 109),Z5463,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2757,Z6612,Z2757,Z2757⟩⟩,⟨⟨Z967,Z3719,(R (R (R Z7729 u28 28) u64 64) u128 128),Z967⟩,⟨(R u80 Z1640 80),Z4676,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u106 Z2271 106),Z5582,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z2878,(R Z6830 u28 28),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3060,Z7089,(R u65 Z66 65)⟩,⟨Z1145,(R Z4001 u72 72),Z1145,Z1145⟩,⟨Z1856,(R Z4850 u72 72),Z1856,Z1856⟩,⟨(R u113 Z2514 113),Z5788,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u14 Z264 14),Z3351,Z7378,(R u14 Z264 14)⟩,⟨(R u90 Z1345 90),Z4330,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u39 Z1990 39),Z5376,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2649,(R Z6356 u24 24),Z2649,Z2649⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z3589,(R (R Z7636 u24 24) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1485 93),Z4520,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u106 Z2184 106),Z5496,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2779,Z6696,Z2779,Z2779⟩⟩,⟨⟨(R (R Z1011 u24 24) u28 28),Z3762,(R (R Z7758 u64 64) u128 128),(R (R Z1011 u24 24) u28 28)⟩,⟨(R Z1734 u42 42),Z4704,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u45 Z2306 45),Z5670,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u113 Z2928 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3101 u128 128),(R (R Z7151 u64 64) u128 128),(R u1 Z104 1)⟩,⟨Z1177,(R Z4026 u72 72),Z1177,Z1177⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z4872 u72 72),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2531 49),Z5857,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u39 Z316 39),Z3399,(R Z7505 u24 24),(R u39 Z316 39)⟩,⟨Z1375,Z4362,Z1375,Z1375⟩,⟨(R u39 Z2038 39),Z5407,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2671,(R Z6464 u24 24),Z2671,Z2671⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3639,(R Z7662 u24 24),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z4566,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2213,Z5527,Z2213,Z2213⟩,⟨(R u39 Z2803 39),Z6744,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z1030,Z3813,Z7803,Z1030⟩,⟨(R u39 Z1782 39),Z4724,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5701,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u106 Z2984 106),(R (R Z6882 u64 64) u128 128),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3018,(R Z6975 u24 24),(R u65 Z21 65)⟩,⟨(R u93 Z1082 93),Z3861,(R (R Z7851 u64 64) u128 128),(R u93 Z1082 93)⟩,⟨Z1826,(R Z4802 u72 72),Z1826,Z1826⟩,⟨(R u109 Z2420 109),Z5740,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u12 Z161 12),Z3209,Z7265,(R u12 Z161 12)⟩,⟨Z1232,Z4256,Z1232,Z1232⟩,⟨Z1948,Z5318,Z1948,Z1948⟩,⟨(R u49 Z2588 49),Z5992,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3500,(R (R Z7551 u64 64) u128 128),(R u65 Z434 65)⟩,⟨Z1407,Z4419,Z1407,Z1407⟩,⟨(R (R Z2079 u72 72) u103 103),Z5444,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2736,Z6560,Z2736,Z2736⟩⟩,⟨⟨(R u90 Z929 90),Z3682,(R Z7703 u28 28),(R u90 Z929 90)⟩,⟨(R u93 Z1592 93),Z4607,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2248,Z5557,Z2248,Z2248⟩,⟨Z2846,Z6813,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3043,Z7022,(R u1 Z38 1)⟩,⟨Z1125,Z3884,Z1125,Z1125⟩,⟨Z1844,(R Z4824 u72 72),Z1844,Z1844⟩,⟨(R u49 Z2492 49),Z5760,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3320,(R Z7336 u24 24),(R u65 Z232 65)⟩,⟨(R u93 (R u90 Z1281 90) 93),Z4306,(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,⟨Z1971,Z5358,Z1971,Z1971⟩,⟨Z2633,(R (R Z6100 u64 64) u128 128),Z2633,Z2633⟩⟩,⟨⟨(R u79 Z551 79),Z3540,(R (R (R Z7587 u28 28) u64 64) u128 128),(R u79 Z551 79)⟩,⟨(R Z1464 u76 76),Z4502,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u106 Z2170 106),Z5469,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2764,(R (R Z6628 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨Z980,Z3726,Z7734,Z980⟩,⟨(R Z1654 u128 128),Z4683,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u106 Z2279 106),Z5586,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z2887 u128 128),(R Z6834 u28 28),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3077 u28 28) u64 64),(R (R Z7094 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1160,(R Z4006 u72 72),Z1160,Z1160⟩,⟨Z1860,(R Z4856 u72 72),Z1860,Z1860⟩,⟨(R u113 Z2518 113),Z5806,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z283,Z3361,(R (R Z7391 u64 64) u128 128),Z283⟩,⟨(R u90 Z1349 90),Z4335,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u39 Z2000 39),Z5380,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2659,(R Z6404 u24 24),Z2659,Z2659⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z3613,(R Z7643 u24 24),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1490 93),Z4534,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u106 Z2188 106),Z5500,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2783,(R Z6719 u24 24),Z2783,Z2783⟩⟩,⟨⟨Z1017,Z3769,Z7771,Z1017⟩,⟨(R u106 Z1749 106),Z4710,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u109 Z2315 109),Z5676,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2946,Z6861,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3105,(R (R Z7169 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1181,(R Z4032 u72 72),Z1181,Z1181⟩,⟨(R u109 Z1905 109),(R Z4889 u72 72),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2551 113),Z5861,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3436,(R Z7515 u28 28),(R u79 Z343 79)⟩,⟨(R Z1383 u28 28),Z4367,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2042,Z5411,Z2042,Z2042⟩,⟨Z2675,(R Z6480 u24 24),Z2675,Z2675⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3645,(R (R (R Z7666 u24 24) u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 (R u90 Z1531 90) 93),Z4575,(R u93 (R u90 Z1531 90) 93),(R u93 (R u90 Z1531 90) 93)⟩,⟨Z2223,Z5531,Z2223,Z2223⟩,⟨Z2815,(R (R Z6763 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z1034,Z3826,(R (R Z7814 u64 64) u128 128),Z1034⟩,⟨Z1800,Z4730,Z1800,Z1800⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5705,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R u106 (R u90 Z2988 90) 106),(R Z6890 u28 28),(R u106 (R u90 Z2988 90) 106),(R u106 (R u90 Z2988 90) 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3028,(R (R (R Z6981 u24 24) u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1095,Z3868,Z1095,Z1095⟩,⟨Z1830,(R Z4808 u72 72),Z1830,Z1830⟩,⟨(R Z2456 u64 64),Z5745,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R Z3233 u64 64),Z7278,(R (R Z188 u72 72) u76 76)⟩,⟨Z1240,Z4274,Z1240,Z1240⟩,⟨Z1953,Z5325,Z1953,Z1953⟩,⟨(R u113 Z2602 113),Z6008,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z459,Z3506,Z7562,Z459⟩,⟨Z1411,Z4475,Z1411,Z1411⟩,⟨Z2083,Z5450,Z2083,Z2083⟩,⟨Z2745,Z6572,Z2745,Z2745⟩⟩,⟨⟨Z944,Z3691,(R (R (R Z7711 u28 28) u64 64) u128 128),Z944⟩,⟨Z1606,Z4612,Z1606,Z1606⟩,⟨(R u12 Z2252 12),Z5574,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6820 u24 24),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3047,Z7039,(R u1 Z42 1)⟩,⟨Z1134,Z3963,Z1134,Z1134⟩,⟨Z1848,(R Z4840 u72 72),Z1848,Z1848⟩,⟨(R u113 Z2506 113),Z5778,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z247,Z3326,(R Z7345 u28 28),Z247⟩,⟨(R u93 Z1293 93),Z4312,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1975,Z5364,Z1975,Z1975⟩,⟨Z2639,(R Z6188 u24 24),Z2639,Z2639⟩⟩,⟨⟨(R Z562 u76 76),Z3560,Z7612,(R Z562 u76 76)⟩,⟨(R u29 Z1472 29),Z4507,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u106 Z2175 106),Z5475,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2771,(R (R Z6651 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z986,Z3738,Z7742,Z986⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4688,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2293 u76 76),Z5658,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R Z2891 u128 128),Z6840,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3086,(R Z7111 u24 24),(R u1 Z89 1)⟩,⟨Z1167,(R Z4010 u72 72),Z1167,Z1167⟩,⟨Z1864,(R Z4862 u72 72),Z1864,Z1864⟩,⟨(R u49 Z2523 49),Z5812,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3382,(R Z7489 u24 24),(R Z296 u72 72)⟩,⟨(R u90 Z1354 90),Z4347,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2030,Z5386,Z2030,Z2030⟩,⟨Z2663,Z6420,Z2663,Z2663⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z3617,(R (R (R Z7651 u24 24) u64 64) u128 128),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1497 93),Z4543,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2199,Z5504,Z2199,Z2199⟩,⟨Z2787,Z6724,Z2787,Z2787⟩⟩,⟨⟨Z1022,Z3793,(R (R Z7786 u64 64) u128 128),Z1022⟩,⟨(R u106 Z1753 106),Z4714,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u109 Z2320 109),Z5693,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z2970 u26 26) u42 42),(R (R Z6868 u64 64) u128 128),(R (R Z2970 u26 26) u42 42),(R (R Z2970 u26 26) u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u109 (R u93 Z3141 93) 109),(R (R Z7187 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1187,(R Z4036 u72 72),Z1187,Z1187⟩,⟨Z1924,(R Z4893 u72 72),Z1924,Z1924⟩,⟨(R u113 Z2555 113),Z5865,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z360,Z3452,Z7527,Z360⟩,⟨Z1390,Z4384,Z1390,Z1390⟩,⟨Z2046,Z5416,Z2046,Z2046⟩,⟨Z2679,(R Z6496 u28 28),Z2679,Z2679⟩⟩,⟨⟨Z883,Z3652,(R Z7673 u24 24),Z883⟩,⟨(R u29 Z1554 29),Z4582,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2230,Z5537,Z2230,Z2230⟩,⟨Z2822,Z6774,Z2822,Z2822⟩⟩,⟨⟨Z1038,Z3832,Z7823,Z1038⟩,⟨(R Z1813 u103 103),(R Z4785 u72 72),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5711,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R u106 (R u90 Z2992 90) 106),(R Z6920 u24 24),(R u106 (R u90 Z2992 90) 106),(R u106 (R u90 Z2992 90) 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3032,(R (R Z7000 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1114,Z3876,Z1114,Z1114⟩,⟨Z1834,(R Z4812 u72 72),Z1834,Z1834⟩,⟨(R (R Z2460 u16 16) u64 64),Z5749,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z3258 u128 128),Z7311,(R (R Z193 u72 72) u76 76)⟩,⟨(R Z1250 u72 72),Z4289,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z1960,Z5334,Z1960,Z1960⟩,⟨(R u113 Z2612 113),Z6024,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z3514,(R Z7572 u24 24),(R u106 (R u90 Z505 90) 106)⟩,⟨(R u90 Z1443 90),Z4489,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5458,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2750,Z6592,Z2750,Z2750⟩⟩,⟨⟨Z957,Z3704,(R Z7718 u28 28),Z957⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z4617,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u12 Z2262 12),Z5578,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2870,(R Z6824 u24 24),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3051,(R Z7084 u28 28),(R u65 Z62 65)⟩,⟨Z1140,(R Z3992 u72 72),Z1140,Z1140⟩,⟨Z1852,(R Z4846 u72 72),Z1852,Z1852⟩,⟨(R u113 Z2510 113),Z5784,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u14 Z258 14),Z3333,(R (R Z7361 u64 64) u128 128),(R u14 Z258 14)⟩,⟨(R u90 Z1341 90),Z4325,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u39 Z1983 39),Z5370,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2645,(R Z6248 u24 24),Z2645,Z2645⟩⟩,⟨⟨(R u12 Z580 12),Z3575,(R (R Z7622 u64 64) u128 128),(R u12 Z580 12)⟩,⟨(R u29 Z1477 29),Z4512,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u106 Z2179 106),Z5479,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2775,Z6676,Z2775,Z2775⟩⟩,⟨⟨Z993,Z3758,Z7748,Z993⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4692,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2300 45),Z5666,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u49 Z2901 49),(R (R Z6847 u64 64) u128 128),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3093,Z7137,(R u1 Z100 1)⟩,⟨(R Z1172 u24 24),(R Z4014 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1868,(R Z4866 u72 72),Z1868,Z1868⟩,⟨(R u49 Z2527 49),Z5816,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z300,Z3393,Z7496,Z300⟩,⟨(R u90 Z1358 90),Z4352,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u39 Z2034 39),Z5403,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2667,Z6444,Z2667,Z2667⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z3632,(R Z7655 u24 24),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z4551,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2209,Z5508,Z2209,Z2209⟩,⟨(R u39 Z2795 39),Z6735,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨Z1026,Z3800,(R (R Z7796 u64 64) u128 128),Z1026⟩,⟨Z1761,Z4719,Z1761,Z1761⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5697,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R u90 Z2976 90),Z6874,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3158,(R (R Z7227 u24 24) u28 28),(R u12 Z146 12)⟩,⟨Z1196,(R Z4042 u72 72),Z1196,Z1196⟩,⟨Z1936,(R Z4897 u72 72),Z1936,Z1936⟩,⟨Z2574,Z5870,Z2574,Z2574⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3458,Z7535,(R (R Z377 u16 16) u24 24)⟩,⟨Z1394,Z4402,Z1394,Z1394⟩,⟨Z2050,Z5422,Z2050,Z2050⟩,⟨(R u113 Z2708 113),(R Z6524 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z907 u26 26),Z3658,(R (R (R Z7681 u24 24) u64 64) u128 128),(R Z907 u26 26)⟩,⟨(R u29 Z1566 29),Z4587,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2236,Z5545,Z2236,Z2236⟩,⟨Z2835,(R Z6795 u28 28),Z2835,Z2835⟩⟩,⟨⟨Z1042,Z3847,(R (R Z7831 u64 64) u128 128),Z1042⟩,⟨Z1818,(R Z4793 u72 72),Z1818,Z1818⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5715,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3006,Z6950,Z3006,Z3006⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3015,(R (R Z6971 u24 24) u28 28),(R u1 Z18 1)⟩,⟨(R u93 Z1070 93),Z3857,(R (R Z7842 u64 64) u128 128),(R u93 Z1070 93)⟩,⟨Z1823,(R Z4798 u72 72),Z1823,Z1823⟩,⟨(R u109 Z2409 109),Z5723,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u12 Z158 12),(R Z3206 u128 128),(R Z7242 u28 28),(R u12 Z158 12)⟩,⟨Z1228,(R Z4048 u72 72),Z1228,Z1228⟩,⟨Z1945,(R Z4902 u72 72),Z1945,Z1945⟩,⟨(R u49 Z2579 49),Z5980,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3495,Z7546,(R u1 Z414 1)⟩,⟨Z1404,Z4414,Z1404,Z1404⟩,⟨Z2073,Z5429,Z2073,Z2073⟩,⟨(R u113 Z2726 113),Z6544,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u90 Z924 90),Z3677,(R Z7691 u28 28),(R u90 Z924 90)⟩,⟨(R u93 Z1583 93),Z4600,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2241,Z5553,Z2241,Z2241⟩,⟨Z2840,(R Z6807 u28 28),Z2840,Z2840⟩⟩⟩,⟨⟨⟨Z35,Z3038,(R (R Z7015 u64 64) u128 128),Z35⟩,⟨(R Z1121 u24 24),Z3881,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1840,(R Z4821 u72 72),Z1840,Z1840⟩,⟨(R u80 Z2476 80),Z5757,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R u65 Z221 65),Z3317,(R (R Z7331 u64 64) u128 128),(R u65 Z221 65)⟩,⟨(R u29 Z1266 29),Z4296,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1967,Z5353,Z1967,Z1967⟩,⟨(R u113 Z2617 113),Z6064,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u12 Z521 12),Z3531,(R Z7582 u28 28),(R u12 Z521 12)⟩,⟨(R u90 Z1452 90),Z4498,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u106 Z2164 106),Z5464,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2759,Z6616,Z2759,Z2759⟩⟩,⟨⟨Z969,Z3721,(R (R (R Z7731 u28 28) u64 64) u128 128),Z969⟩,⟨(R u80 Z1644 80),Z4677,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2273,Z5583,Z2273,Z2273⟩,⟨Z2879,(R Z6831 u28 28),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3066,Z7091,(R u65 Z67 65)⟩,⟨Z1146,(R Z4002 u72 72),Z1146,Z1146⟩,⟨Z1857,(R Z4853 u72 72),Z1857,Z1857⟩,⟨(R u113 Z2515 113),Z5803,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u14 Z265 14),Z3352,(R (R Z7382 u64 64) u128 128),(R u14 Z265 14)⟩,⟨(R u90 Z1346 90),Z4332,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u39 Z1996 39),Z5377,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2650,Z6367,Z2650,Z2650⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z3591,(R (R Z7637 u24 24) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1486 93),Z4529,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u106 Z2185 106),Z5497,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2780,(R (R Z6700 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z3763,(R (R Z7762 u64 64) u128 128),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1735,Z4706,Z1735,Z1735⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5671,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u113 Z2933 113),Z6856,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3102,Z7153,(R u65 Z115 65)⟩,⟨Z1178,(R Z4027 u72 72),Z1178,Z1178⟩,⟨(R u45 Z1879 45),(R Z4873 u72 72),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2532 49),Z5858,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u39 Z319 39),Z3432,(R Z7506 u24 24),(R u39 Z319 39)⟩,⟨Z1380,Z4364,Z1380,Z1380⟩,⟨(R u39 Z2039 39),Z5408,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2672,(R Z6468 u24 24),Z2672,Z2672⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3641,(R Z7663 u24 24),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 (R u90 Z1527 90) 93),Z4567,(R u93 (R u90 Z1527 90) 93),(R u93 (R u90 Z1527 90) 93)⟩,⟨Z2214,Z5528,Z2214,Z2214⟩,⟨(R u39 Z2804 39),(R Z6752 u24 24),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z1031,Z3814,(R (R Z7807 u64 64) u128 128),Z1031⟩,⟨(R u39 Z1783 39),Z4726,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u45 Z2337 45),Z5702,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u90 Z2985 90),(R (R Z6883 u64 64) u128 128),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3019,(R Z6976 u24 24),(R u65 Z22 65)⟩,⟨(R u93 Z1083 93),Z3863,(R (R Z7852 u64 64) u128 128),(R u93 Z1083 93)⟩,⟨Z1827,(R Z4803 u72 72),Z1827,Z1827⟩,⟨(R u109 (R u79 Z2421 79) 109),Z5741,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩⟩,⟨⟨Z164,Z3211,(R (R Z7271 u64 64) u128 128),Z164⟩,⟨Z1234,Z4260,Z1234,Z1234⟩,⟨Z1949,Z5321,Z1949,Z1949⟩,⟨(R u49 Z2589 49),Z5996,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3501,Z7552,(R u65 Z446 65)⟩,⟨Z1408,Z4470,Z1408,Z1408⟩,⟨(R (R Z2080 u72 72) u103 103),Z5445,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2737,Z6564,Z2737,Z2737⟩⟩,⟨⟨Z932,Z3684,(R (R (R Z7704 u28 28) u64 64) u128 128),Z932⟩,⟨(R u93 (R u79 Z1593 79) 93),Z4608,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u12 Z2249 12),Z5558,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2852,(R (R Z6817 u64 64) u128 128),Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3044,(R (R Z7030 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1127,Z3885,Z1127,Z1127⟩,⟨Z1845,(R Z4825 u72 72),Z1845,Z1845⟩,⟨(R u49 Z2500 49),Z5775,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3321,(R Z7341 u24 24),(R u65 Z233 65)⟩,⟨(R u93 (R u90 Z1286 90) 93),Z4308,(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨Z1972,Z5361,Z1972,Z1972⟩,⟨Z2635,Z6116,Z2635,Z2635⟩⟩,⟨⟨(R u79 Z555 79),Z3542,(R (R Z7596 u64 64) u128 128),(R u79 Z555 79)⟩,⟨(R u29 Z1468 29),Z4503,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u106 Z2171 106),Z5470,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2768,Z6632,Z2768,Z2768⟩⟩,⟨⟨Z983,Z3733,Z7735,Z983⟩,⟨Z1659,Z4684,Z1659,Z1659⟩,⟨(R u106 Z2280 106),Z5653,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z2888 u128 128),(R Z6837 u28 28),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3078 u28 28) u64 64),(R Z7095 u24 24),(R u65 Z71 65)⟩,⟨Z1161,(R Z4007 u72 72),Z1161,Z1161⟩,⟨Z1861,(R Z4857 u72 72),Z1861,Z1861⟩,⟨(R u113 Z2519 113),Z5807,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z292,Z3370,(R (R Z7394 u64 64) u128 128),Z292⟩,⟨(R u90 Z1350 90),Z4336,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u39 Z2001 39),Z5381,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2660,(R Z6408 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z3614,(R Z7644 u24 24),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1492 93),Z4538,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2189,Z5501,Z2189,Z2189⟩,⟨Z2784,Z6721,Z2784,Z2784⟩⟩,⟨⟨Z1019,Z3771,(R (R Z7775 u64 64) u128 128),Z1019⟩,⟨Z1750,Z4711,Z1750,Z1750⟩,⟨(R u109 Z2316 109),Z5677,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2947,(R (R Z6862 u64 64) u128 128),Z2947,Z2947⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u45 (R u29 Z3115 29) 45),(R (R Z7172 u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1183,(R Z4033 u72 72),Z1183,Z1183⟩,⟨(R u109 Z1906 109),(R Z4890 u72 72),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2552 113),Z5862,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3437,(R (R (R Z7521 u28 28) u64 64) u128 128),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1384 u28 28),Z4374,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2043,Z5412,Z2043,Z2043⟩,⟨Z2676,(R Z6484 u24 24),Z2676,Z2676⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3647,(R Z7667 u24 24),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 (R u90 Z1533 90) 93),Z4576,(R u93 (R u90 Z1533 90) 93),(R u93 (R u90 Z1533 90) 93)⟩,⟨Z2224,Z5532,Z2224,Z2224⟩,⟨Z2817,(R Z6767 u24 24),Z2817,Z2817⟩⟩,⟨⟨Z1035,Z3827,(R (R Z7817 u64 64) u128 128),Z1035⟩,⟨Z1801,Z4731,Z1801,Z1801⟩,⟨(R u109 Z2357 109),Z5706,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u106 Z2989 106),Z6893,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3029,(R Z6983 u28 28),(R u65 Z26 65)⟩,⟨Z1101,Z3873,Z1101,Z1101⟩,⟨Z1831,(R Z4809 u72 72),Z1831,Z1831⟩,⟨(R Z2457 u16 16),Z5746,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z3234 u64 64),(R (R Z7282 u64 64) u128 128),(R (R Z189 u72 72) u76 76)⟩,⟨Z1242,Z4276,Z1242,Z1242⟩,⟨Z1954,Z5326,Z1954,Z1954⟩,⟨(R u113 Z2603 113),Z6012,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z3508,(R (R Z7567 u24 24) u28 28),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1412,Z4478,Z1412,Z1412⟩,⟨(R u45 Z2095 45),Z5452,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2746,Z6576,Z2746,Z2746⟩⟩,⟨⟨Z945,Z3694,(R Z7713 u28 28),Z945⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z4614,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨Z2259,Z5575,Z2259,Z2259⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6821 u24 24),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3048,Z7054,(R u1 Z43 1)⟩,⟨Z1135,(R Z3986 u72 72),Z1135,Z1135⟩,⟨Z1849,(R Z4843 u72 72),Z1849,Z1849⟩,⟨(R u113 Z2507 113),Z5780,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u14 Z249 14),Z3327,(R Z7346 u28 28),(R u14 Z249 14)⟩,⟨(R u90 Z1335 90),Z4316,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z1976,Z5367,Z1976,Z1976⟩,⟨Z2640,(R Z6192 u28 28),Z2640,Z2640⟩⟩,⟨⟨(R u12 Z567 12),Z3561,Z7613,(R u12 Z567 12)⟩,⟨(R u29 Z1473 29),Z4508,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u106 Z2176 106),Z5476,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2772,(R (R Z6652 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨Z988,Z3739,Z7743,Z988⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4689,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2297 45),Z5660,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2892 u128 128),Z6841,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3087,(R Z7112 u24 24),(R u1 Z91 1)⟩,⟨(R Z1169 u24 24),(R Z4011 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1865,(R Z4863 u72 72),Z1865,Z1865⟩,⟨(R u49 Z2524 49),Z5813,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3384,(R Z7490 u28 28),(R (R Z297 u72 72) u78 78)⟩,⟨(R u90 Z1355 90),Z4349,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u39 Z2031 39),Z5387,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2664,Z6432,Z2664,Z2664⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z3618,(R Z7652 u24 24),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z4546,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2203,Z5505,Z2203,Z2203⟩,⟨Z2791,Z6725,Z2791,Z2791⟩⟩,⟨⟨Z1023,Z3794,(R (R Z7790 u64 64) u128 128),Z1023⟩,⟨(R u106 Z1755 106),Z4715,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u109 Z2322 109),Z5694,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z2971 u26 26) u42 42),Z6869,(R (R Z2971 u26 26) u42 42),(R (R Z2971 u26 26) u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u109 (R u93 Z3147 93) 109),Z7206,(R u65 Z129 65)⟩,⟨Z1190,(R Z4038 u72 72),Z1190,Z1190⟩,⟨Z1925,(R Z4894 u72 72),Z1925,Z1925⟩,⟨(R u113 Z2556 113),Z5866,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z366,Z3454,Z7532,Z366⟩,⟨Z1391,Z4387,Z1391,Z1391⟩,⟨Z2047,Z5417,Z2047,Z2047⟩,⟨Z2680,(R Z6504 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R Z904 u26 26),Z3653,(R Z7674 u24 24),(R Z904 u26 26)⟩,⟨(R u29 Z1555 29),Z4583,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2232,Z5539,Z2232,Z2232⟩,⟨Z2828,Z6777,Z2828,Z2828⟩⟩,⟨⟨Z1039,Z3842,Z7824,Z1039⟩,⟨(R Z1814 u103 103),(R Z4787 u72 72),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u109 Z2363 109),Z5712,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z2999,Z6924,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3033,Z7001,(R u65 Z30 65)⟩,⟨(R Z1116 u24 24),Z3877,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1835,(R Z4814 u72 72),Z1835,Z1835⟩,⟨(R (R Z2461 u16 16) u64 64),Z5750,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3259 u128 128),Z7318,(R u1 Z195 1)⟩,⟨(R Z1251 u72 72),Z4291,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1961,Z5335,Z1961,Z1961⟩,⟨(R u113 Z2613 113),(R (R Z6028 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z512,Z3521,(R (R (R Z7577 u24 24) u64 64) u128 128),Z512⟩,⟨Z1444,Z4490,Z1444,Z1444⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5460,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2751,(R (R Z6600 u64 64) u128 128),Z2751,Z2751⟩⟩,⟨⟨Z959,Z3706,(R (R (R Z7722 u28 28) u64 64) u128 128),Z959⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z4618,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R Z2263 u42 42),Z5579,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z2872,(R Z6827 u24 24),Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3052,Z7085,(R u65 Z63 65)⟩,⟨Z1142,(R Z3994 u72 72),Z1142,Z1142⟩,⟨Z1853,(R Z4847 u72 72),Z1853,Z1853⟩,⟨(R u113 Z2511 113),Z5785,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3335,(R (R Z7369 u64 64) u128 128),(R u14 Z261 14)⟩,⟨(R u90 Z1342 90),Z4326,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u39 Z1984 39),Z5371,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2646,Z6276,Z2646,Z2646⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z3577,(R (R Z7633 u24 24) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1479 29),Z4515,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u106 Z2180 106),Z5480,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2776,Z6680,Z2776,Z2776⟩⟩,⟨⟨Z999,Z3759,Z7749,Z999⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4694,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2302 45),Z5667,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u49 Z2902 49),Z6848,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3098,(R (R Z7144 u64 64) u128 128),(R u1 Z101 1)⟩,⟨(R Z1173 u24 24),(R Z4015 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1869,(R Z4867 u72 72),Z1869,Z1869⟩,⟨(R u49 Z2528 49),Z5853,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z303,Z3394,(R (R Z7500 u64 64) u128 128),Z303⟩,⟨(R u90 Z1359 90),Z4353,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u39 Z2035 39),Z5404,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2668,(R (R Z6448 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z3633,(R (R (R Z7659 u24 24) u64 64) u128 128),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u29 Z1504 29),Z4552,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2210,Z5522,Z2210,Z2210⟩,⟨Z2796,(R Z6736 u24 24),Z2796,Z2796⟩⟩,⟨⟨Z1027,Z3801,Z7797,Z1027⟩,⟨Z1765,Z4720,Z1765,Z1765⟩,⟨Z2329,Z5698,Z2329,Z2329⟩,⟨(R u106 Z2978 106),Z6875,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z3181 u64 64),(R Z7231 u24 24),(R u12 Z150 12)⟩,⟨Z1197,(R Z4043 u72 72),Z1197,Z1197⟩,⟨Z1937,(R Z4898 u72 72),Z1937,Z1937⟩,⟨Z2575,Z5871,Z2575,Z2575⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3488,Z7536,(R (R Z378 u16 16) u24 24)⟩,⟨Z1395,Z4404,Z1395,Z1395⟩,⟨Z2056,Z5425,Z2056,Z2056⟩,⟨(R u113 Z2713 113),(R Z6528 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z908 u26 26),Z3660,(R (R (R Z7684 u24 24) u64 64) u128 128),(R Z908 u26 26)⟩,⟨(R u29 Z1568 29),Z4588,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2237,Z5547,Z2237,Z2237⟩,⟨(R Z2836 u103 103),Z6799,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u29 Z1044 29),Z3848,(R (R Z7832 u64 64) u128 128),(R u29 Z1044 29)⟩,⟨Z1819,(R Z4794 u72 72),Z1819,Z1819⟩,⟨(R u45 Z2385 45),Z5716,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3007,Z6952,Z3007,Z3007⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41630 ok41630)
