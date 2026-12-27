import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s28529 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139648580476958) (lf 57349) (lf 57349)) (node (lf 92919941079177) (lf 7822194193255813709854) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724082829) (lf 1144037463540105280) (lf 114912724082829) (lf 114912724082829)) (lf 140203773452463)) (node (node (lf 9740205152083120300036) (lf 1135006070465912884) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16308920467) (lf 6641611585233067819048) (lf 16308920467) (lf 16308920467)) (node (lf 5704818709) (lf 90169349013516) (lf 5704818709) (lf 5704818709)) (lf 208915598835772)) (node (node (lf 44531361898505) (lf 963886874261880899) (lf 44531361898505) (lf 44531361898505)) (node (lf 8389140541) (lf 7896107278036934131756) (lf 8389140541) (lf 8389140541)) (node (lf 778271) (lf 114359142055956) (lf 778271) (lf 778271)) (lf 3457327)) (node (node (lf 10671546511) (lf 9297942718657935556624) (lf 10671546511) (lf 10671546511)) (node (lf 5839069255) (lf 8264961099116549947444) (lf 5839069255) (lf 5839069255)) (node (lf 15638257863) (lf 114360350015526) (lf 15638257863) (lf 15638257863)) (lf 3449251))) (node (node (node (lf 1204363) (lf 1008898681950724136) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 7084360459103108497438) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898083468) (lf 8265096220299510841420) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577880275)) (node (node (lf 13624254603) (lf 1135007169977540662) (lf 13624254603) (lf 13624254603)) (node (lf 134702859460757) (lf 7896071247040891846696) (lf 134702859460757) (lf 134702859460757)) (node (lf 7986667591) (lf 6124985643284297842702) (lf 7986667591) (lf 7986667591)) (lf 3260675)) (node (node (lf 12013707411) (lf 1135030262339436640) (lf 12013707411) (lf 12013707411)) (node (lf 4362592303) (lf 1144037462197927980) (lf 4362592303) (lf 4362592303)) (node (lf 942147) (lf 9003074038853966594068) (lf 942147) (lf 942147)) (lf 3547567)) (node (node (lf 1351843) (lf 9297978747454954586128) (lf 1351843) (lf 1351843)) (node (lf 7047028807) (lf 8265096207105371308084) (lf 7047028807) (lf 7047028807)) (node (lf 15638257833) (lf 130855037943876) (lf 15638257833) (lf 15638257833)) (lf 878296495001272336))) (node (node (node (lf 10000375941) (lf 1135001675037114412) (lf 10000375941) (lf 10000375941)) (node (lf 1062952877763674276) (lf 7527136360068471586846) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5436448785) (lf 1144052858179518550) (lf 5436448785) (lf 5436448785)) (lf 16980549813)) (node (node (lf 112711552835723) (lf 1008911876090257472) (lf 112711552835723) (lf 112711552835723)) (node (lf 135801968418967) (lf 1144052855092510760) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108007568553853078) (lf 7674593210272011567118) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3457297)) (node (node (lf 1237015) (lf 7822131135164449013776) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 9297978763947629002798) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 135249997512726) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408215)) (node (node (lf 8412526040113757855906) (lf 7896125277042280857616) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107132035271) (lf 8265042165009354391606) (lf 128107132035271) (lf 128107132035271)) (node (lf 1071986469458493610) (lf 1900648) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 1008913528579162128))) (node (node (node (lf 4765048839) (lf 139649655005230) (lf 4765048839) (lf 4765048839)) (node (lf 131403384938639) (lf 1144026466141962270) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206673) (lf 7674737322161552801800) (lf 15101206673) (lf 15101206673)) (lf 16577781943)) (node (node (lf 2080497671) (lf 1135017070347386952) (lf 2080497671) (lf 2080497671)) (node (lf 499763) (lf 1144013272941756460) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 6051207677487115059220) (lf 1827019) (lf 1827019)) (lf 3473695)) (node (node (lf 7896026205551422750854) (lf 7084324422609508073488) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 97926681079912863791333380) (lf 7896125293534955274286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 8560036937906308562980) (lf 15906676933) (lf 15906676933)) (lf 3473761)) (node (node (lf 6715398561535624495238) (lf 6641584558137745408030) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15772262603) (lf 8265042170506912530496) (lf 15772262603) (lf 15772262603)) (node (lf 16980484269) (lf 9003056051943247773766) (lf 16980484269) (lf 16980484269)) (lf 819741998096760862)))) (node (node (node (node (lf 548871) (lf 783718705078321192) (lf 548871) (lf 548871)) (node (lf 92919873962120) (lf 1144008873955655710) (lf 92919873962120) (lf 92919873962120)) (node (lf 121510062301381) (lf 9298077857433082495048) (lf 121510062301381) (lf 121510062301381)) (lf 16040927441)) (node (node (lf 9731907717) (lf 864791194952532022) (lf 9731907717) (lf 9731907717)) (node (lf 3557187605) (lf 9297942731852075089960) (lf 3557187605) (lf 3557187605)) (node (lf 117112149942421) (lf 91268860657676) (lf 117112149942421) (lf 117112149942421)) (lf 139104597409980)) (node (node (lf 1225023080250851340) (lf 1135023662652096579) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 499757) (lf 7822338316140471222316) (lf 499757) (lf 499757)) (node (lf 17114587351) (lf 7305793440084505690132) (lf 17114587351) (lf 17114587351)) (lf 3211577)) (node (node (lf 999903581552427150) (lf 7379508356586416799760) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 118210990497927) (lf 7896071253637961613364) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 1359910) (lf 16040911015) (lf 16040911015)) (lf 3391869))) (node (node (node (lf 1597587) (lf 783720904101576748) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 7896017198347805163550) (lf 1417261) (lf 1417261)) (node (lf 5436399631) (lf 9298122895628379537484) (lf 5436399631) (lf 5436399631)) (lf 68727329415221)) (node (node (lf 1155085) (lf 900827140743299136) (lf 1155085) (lf 1155085)) (node (lf 1098981675319574676) (lf 7822320299542938452008) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 103367511432038389123694614) (lf 8707529813608332689422) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3326211)) (node (node (lf 1220629) (lf 139653009899587) (lf 1220629) (lf 1220629)) (node (lf 4228243487) (lf 7379508373079091216430) (lf 4228243487) (lf 4228243487)) (node (lf 1990885) (lf 8560027923010472411158) (lf 1990885) (lf 1990885)) (lf 3260743)) (node (node (lf 1351717) (lf 7822284257551779889168) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 9298122882434240004148) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241481) (lf 127556637229126) (lf 15638241481) (lf 15638241481)) (lf 864770297587589136))) (node (node (node (lf 13221666949) (lf 810743593928343587) (lf 13221666949) (lf 13221666949)) (node (lf 1062952877763625100) (lf 9298023791147809767454) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750395977) (lf 78074452492296) (lf 53331750395977) (lf 53331750395977)) (lf 139104664461525)) (node (node (lf 112711552835717) (lf 1135014321366990912) (lf 112711552835717) (lf 112711552835717)) (node (lf 855784546461073558) (lf 7527055302971760164908) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510256201) (lf 107761669537806) (lf 6510256201) (lf 6510256201)) (lf 3162391)) (node (node (lf 12282159251) (lf 1144001176434622480) (lf 12282159251) (lf 12282159251)) (node (lf 565315) (lf 7822284274044454305838) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 8707745990788493377558) (lf 7047258181) (lf 7047258181)) (lf 3277145)) (node (node (lf 1368103) (lf 7896161305839299887120) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 1144026467752575030) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792233005) (lf 7674737355146901635140) (lf 68726792233005) (lf 68726792233005)) (lf 139648916652048))) (node (node (node (lf 10134610055) (lf 864790088998453300) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664260750) (lf 1144030864188538910) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438002440724053245970) (lf 114358336749576) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 140204310323383)) (node (node (lf 96217938927759) (lf 954875284275494988) (lf 96217938927759) (lf 96217938927759)) (node (lf 1414164371881738282) (lf 8264961094718503436332) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 15101305037) (lf 7674521155976508391444) (lf 15101305037) (lf 15101305037)) (lf 3260709)) (node (node (lf 1220745) (lf 7895981161854204739600) (lf 1220745) (lf 1220745)) (node (lf 125907840344261) (lf 7896161322331974303790) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 114360215797796) (lf 15369543845) (lf 15369543845)) (lf 3309923)) (node (node (lf 8486322024707295297670) (lf 7527028273677414498334) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 7896125303430559924288) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 135253889826896) (lf 130307497500845) (lf 130307497500845)) (lf 900806791725080606)))) (node (node (node (node (lf 1138821) (lf 864783498371137576) (lf 1138821) (lf 1138821)) (node (lf 127554691580040) (lf 7379481342685233922078) (lf 127554691580040) (lf 127554691580040)) (node (lf 130306960629957) (lf 1144030867007111240) (lf 130306960629957) (lf 130306960629957)) (lf 130857723298000)) (node (node (lf 13490069641) (lf 954863187500105782) (lf 13490069641) (lf 13490069641)) (node (lf 7852171285) (lf 7822230227550390878248) (lf 7852171285) (lf 7852171285)) (node (lf 1098999269653364932) (lf 127552744914956) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 140204243271902)) (node (node (lf 114908697059465) (lf 139652205404244) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953559213) (lf 1144026467081486380) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 8560181044298291658772) (lf 1843297) (lf 1843297)) (lf 3473723)) (node (node (lf 1581201) (lf 8264952072126085890064) (lf 1581201) (lf 1581201)) (node (lf 1035937878814244998) (lf 7527172400960118521908) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1908841) (lf 9002902911963730853926) (lf 1908841) (lf 1908841)) (lf 3539325))) (node (node (node (lf 4630618117) (lf 878307491996762156) (lf 4630618117) (lf 4630618117)) (node (lf 11068532865973856059428) (lf 7379517371482252951582) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12322848423588385046542) (lf 1144052857508429900) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 16980549875)) (node (node (lf 3020038157) (lf 954868685058244672) (lf 3020038157) (lf 3020038157)) (node (lf 3691405351) (lf 8265060171711282511912) (lf 3691405351) (lf 3691405351)) (node (lf 135804653068487) (lf 7231862345302922264590) (lf 135804653068487) (lf 135804653068487)) (lf 3482023)) (node (node (lf 10182981059645083369476) (lf 139654889758844) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 17114341567) (lf 8264952088618760306734) (lf 17114341567) (lf 17114341567)) (node (lf 1990887) (lf 7674593214670058078230) (lf 1990887) (lf 1990887)) (lf 3490125)) (node (node (lf 99517413531813) (lf 1144019868132573200) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259970569) (lf 1144052855897817140) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638012073) (lf 1622086) (lf 15638012073) (lf 15638012073)) (lf 900799095143686160))) (node (node (node (lf 1006706695) (lf 878307492130979886) (lf 1006706695) (lf 1006706695)) (node (lf 11142328850567594852390) (lf 7896107270340352737310) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 123709085556937) (lf 107761266884616) (lf 123709085556937) (lf 123709085556937)) (lf 2023543)) (node (node (lf 918828891447050372) (lf 918844280247222339) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1107989974220062870) (lf 9297942734051098345516) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 189122443116616) (lf 129751902421006) (lf 189122443116616) (lf 189122443116616)) (lf 3391773)) (node (node (lf 14429708439) (lf 6715371526736136437776) (lf 14429708439) (lf 14429708439)) (node (lf 1614019) (lf 1144019870145839150) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 8707754997987748134934) (lf 7852564549) (lf 7852564549)) (lf 3391835)) (node (node (lf 100617059377319) (lf 8265105194513416765456) (lf 100617059377319) (lf 100617059377319)) (node (lf 936859236700815496) (lf 8265105215404137693238) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726061) (lf 9002947964452679057476) (lf 15906726061) (lf 15906726061)) (lf 756691603313459230))) (node (node (node (lf 13355901063) (lf 918833285130903604) (lf 13355901063) (lf 13355901063)) (node (lf 3691421747) (lf 9298167906335885885470) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 78074720927756) (lf 16309215443) (lf 16309215443)) (lf 16510779624)) (node (node (lf 711647915559436422) (lf 1008918477656555596) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1564851) (lf 7527136367765052981292) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 8707601874500905631764) (lf 16980353229) (lf 16980353229)) (lf 3260711)) (node (node (lf 19059408908) (lf 6641611572038928285712) (lf 19059408908) (lf 19059408908)) (node (lf 125908377247941) (lf 8265105211006091182126) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274567) (lf 107763145932836) (lf 7047274567) (lf 7047274567)) (lf 3309929)) (node (node (lf 57727112241189) (lf 9297915704756752678942) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162573) (lf 7896161332227578953792) (lf 59928820162573) (lf 59928820162573)) (lf 7449960495) (lf 954849988058832926)))) (node (node (node (node (lf 1138823) (lf 954855485616971816) (lf 1138823) (lf 1138823)) (node (lf 90068884478223274941366282) (lf 8264925058224903012382) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8117504253868195217548) (lf 9298167929425630068808) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7986913395)) (node (node (lf 1006739467) (lf 1008906383028650038) (lf 1006739467) (lf 1006739467)) (node (lf 134702322573477) (lf 7527091329569755938856) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002017000365523092) (lf 107761535320076) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1148553160883421374)) (node (node (lf 14026940553) (lf 1135024762163740739) (lf 14026940553) (lf 14026940553)) (node (lf 16980091053) (lf 8265105209906579554348) (lf 16980091053) (lf 16980091053)) (node (lf 123709958095056) (lf 9002947938064399990804) (lf 123709958095056) (lf 123709958095056)) (lf 3408193)) (node (node (lf 303139) (lf 7527091316375616405520) (lf 303139) (lf 303139)) (node (lf 4899528773) (lf 7896125296833490157620) (lf 4899528773) (lf 4899528773)) (node (lf 1621353597059530792) (lf 108864805060676) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 878288798419763216))) (node (node (node (lf 9463472261) (lf 954870334929666092) (lf 9463472261) (lf 9463472261)) (node (lf 103915460010125) (lf 8264961087021922041886) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322920488879004368910) (lf 1144037464882282580) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 139104664576181)) (node (node (lf 5167751181) (lf 963875879145463872) (lf 5167751181) (lf 5167751181)) (node (lf 7986405399) (lf 8265096200508301541416) (lf 7986405399) (lf 7986405399)) (node (lf 1108007568553951430) (lf 9076536752677232869390) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3326217)) (node (node (lf 12147925125) (lf 6641539514444890226704) (lf 12147925125) (lf 12147925125)) (node (lf 12819226783) (lf 7527091332868290822190) (lf 12819226783) (lf 12819226783)) (node (lf 1925315) (lf 127553416003606) (lf 1925315) (lf 1925315)) (lf 3539279)) (node (node (lf 125906229469349) (lf 8265042144118633463824) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047028745) (lf 7896071254737473241142) (lf 7047028745) (lf 7047028745)) (node (lf 15906726091) (lf 134154378182736) (lf 15906726091) (lf 15906726091)) (lf 954842291477438480))) (node (node (node (lf 1543626759) (lf 1008901980485607470) (lf 1543626759) (lf 1543626759)) (node (lf 96218744414351) (lf 7822338308443889827870) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432081) (lf 1114120) (lf 14027432081) (lf 14027432081)) (lf 17114783975)) (node (node (lf 2080514063) (lf 963880284506996808) (lf 2080514063) (lf 2080514063)) (node (lf 4362510377) (lf 7527082324569524437036) (lf 4362510377) (lf 4362510377)) (node (lf 1827037) (lf 8560181040999756775438) (lf 1827037) (lf 1827037)) (lf 3522845)) (node (node (lf 100615985488019) (lf 9297915697060171284496) (lf 100615985488019) (lf 100615985488019)) (node (lf 1613893) (lf 8265042160611307880494) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 8707908120375079010326) (lf 16443580645) (lf 16443580645)) (lf 3539291)) (node (node (lf 127005875314855) (lf 1144037460318879760) (lf 127005875314855) (lf 127005875314855)) (node (lf 1044949476249731208) (lf 1144052856032034870) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16980484325) (lf 8560226107782356140102) (lf 16980484325) (lf 16980484325)) (lf 878297595452440606))) (node (node (node (lf 22541129293831) (lf 1008905283517022260) (lf 22541129293831) (lf 22541129293831)) (node (lf 12148170899) (lf 7527046293573482151976) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 8559955859918876213260) (lf 1744981) (lf 1744981)) (lf 2015464)) (node (node (lf 783713206178758790) (lf 1135019264605519939) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1548349) (lf 9298023798844391161900) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 8560036929110215540756) (lf 794719) (lf 794719)) (lf 3391789)) (node (node (lf 1288081172555022350) (lf 7527055287578597376016) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 8412634141899923931268) (lf 1144037462332145710) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927719) (lf 8707908128071660404772) (lf 7449927719) (lf 7449927719)) (lf 3162479)) (node (node (lf 2751766537) (lf 6715389548831227346974) (lf 2751766537) (lf 2751766537)) (node (lf 12249124497688531386380) (lf 8265105220901695832128) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 17114718439) (lf 1008893184392585246))))) (node (node (node (node (node (lf 155653) (lf 139651064250398) (lf 155653) (lf 155653)) (node (lf 128104447402149) (lf 7895981169550786134046) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886871749) (lf 1144052856703123520) (lf 130305886871749) (lf 130305886871749)) (lf 1144045712696983726)) (node (node (lf 9731907719) (lf 139650057658420) (lf 9731907719) (lf 9731907719)) (node (lf 8929043885775664726162) (lf 7822203205952626606120) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7852433429) (lf 7231862344203410636812) (lf 7852433429) (lf 7852433429)) (lf 208915598770236)) (node (node (lf 44531361882121) (lf 963886881576763476) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094074925) (lf 8265042159511796252716) (lf 4094074925) (lf 4094074925)) (node (lf 15101321431) (lf 127553281785876) (lf 15101321431) (lf 15101321431)) (lf 3506479)) (node (node (lf 14966579351) (lf 1144009972527775760) (lf 14966579351) (lf 14966579351)) (node (lf 6912794631) (lf 7379562419573154644020) (lf 6912794631) (lf 6912794631)) (node (lf 15638257831) (lf 127554489745446) (lf 15638257831) (lf 15638257831)) (lf 3187075))) (node (node (node (lf 1335435) (lf 1008913530189774888) (lf 1335435) (lf 1335435)) (node (lf 15772016811) (lf 7379508364282998194206) (lf 15772016811) (lf 15772016811)) (node (lf 7449747531) (lf 9298113888429124780108) (lf 7449747531) (lf 7449747531)) (lf 16577880243)) (node (node (lf 11476787339) (lf 139650191876150) (lf 11476787339) (lf 11476787339)) (node (lf 134702322458773) (lf 8265006128515753967656) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839052823) (lf 81373390077966) (lf 5839052823) (lf 5839052823)) (lf 3285391)) (node (node (lf 12013723795) (lf 1135030259721961539) (lf 12013723795) (lf 12013723795)) (node (lf 4362592287) (lf 1144052855360946220) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 90170020102166) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178821)) (node (node (lf 1368227) (lf 1144014370574352400) (lf 1368227) (lf 1368227)) (node (lf 4899528713) (lf 9298113875234985246772) (lf 4899528713) (lf 4899528713)) (node (lf 1908965) (lf 135253084520516) (lf 1908965) (lf 1908965)) (lf 783705504496336912))) (node (node (node (lf 11074117765) (lf 139649520787500) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 7822284265248361283614) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510223433) (lf 1144052858850607200) (lf 6510223433) (lf 6510223433)) (lf 16443547861)) (node (node (lf 95117487743109) (lf 1008913531800387648) (lf 95117487743109) (lf 95117487743109)) (node (lf 105015642742935) (lf 6641611587432091074604) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510272597) (lf 8560036925811680657422) (lf 6510272597) (lf 6510272597)) (lf 3195157)) (node (node (lf 47832447049751) (lf 7895918111459421437968) (lf 47832447049751) (lf 47832447049751)) (node (lf 175926223028284) (lf 1144014372587618350) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876069) (lf 1228822) (lf 1876069) (lf 1876069)) (lf 3424599)) (node (node (lf 8412490009117514285188) (lf 8265060158517142978576) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912455614601) (lf 1144024268729286710) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 1933420) (lf 1941613) (lf 1941613)) (lf 1134996725959720976))) (node (node (node (lf 9597689991) (lf 139649654218798) (lf 9597689991) (lf 9597689991)) (node (lf 855780147877691534) (lf 7896161313535881281566) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1008921229187940496) (lf 8560181037701221892104) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16577650871)) (node (node (lf 3154370575) (lf 139651399090243) (lf 3154370575) (lf 3154370575)) (node (lf 499755) (lf 7084369473998944649260) (lf 499755) (lf 499755)) (node (lf 1728715) (lf 6124994653782087483412) (lf 1728715) (lf 1728715)) (lf 3490079)) (node (node (lf 1237141) (lf 7379472327789397770256) (lf 1237141) (lf 1237141)) (node (lf 97926681115941660810297348) (lf 8265060175009817395246) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 9002758795676143108132) (lf 15906676901) (lf 15906676901)) (lf 3490145)) (node (node (lf 8486322024707362447522) (lf 6715371534432717832222) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13758980235) (lf 9298059838636526469184) (lf 13758980235) (lf 13758980235)) (node (lf 15906480301) (lf 127556637229126) (lf 15906480301) (lf 15906480301)) (lf 864780749256523806)))) (node (node (node (node (lf 548883) (lf 878297596123529256) (lf 548883) (lf 548883)) (node (lf 127554691580068) (lf 6641611579735509680158) (lf 127554691580068) (lf 127554691580068)) (node (lf 130306155323589) (lf 1144026468960534600) (lf 130306155323589) (lf 130306155323589)) (lf 15906709713)) (node (node (lf 11342520453) (lf 864791188510081078) (lf 11342520453) (lf 11342520453)) (node (lf 64324987412501) (lf 1144009974138388520) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206597) (lf 107761535320076) (lf 134705007206597) (lf 134705007206597)) (lf 139104597278908)) (node (node (lf 1225023080250851336) (lf 139652204494883) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 8389107757) (lf 7896125292435443646508) (lf 8389107757) (lf 8389107757)) (node (lf 14967038111) (lf 7674728321559367811092) (lf 14967038111) (lf 14967038111)) (lf 3277113)) (node (node (lf 1302673) (lf 7527082309176361648144) (lf 1302673) (lf 1302673)) (node (lf 127007083520135) (lf 8265006135112823734324) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577781959) (lf 8707745999584586399782) (lf 16577781959) (lf 16577781959)) (lf 3416479))) (node (node (node (lf 7158066364012550996100) (lf 810742501865848876) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403964941) (lf 8264952079822667284510) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449747471) (lf 1144031966787190860) (lf 7449747471) (lf 7449747471)) (lf 68727329300533)) (node (node (lf 1140957195) (lf 918839888039215168) (lf 1140957195) (lf 1140957195)) (node (lf 1098977826827436180) (lf 7896107275837910876200) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804116164807) (lf 6051207674188580175886) (lf 135804116164807) (lf 135804116164807)) (lf 3350935)) (node (node (lf 3556941843) (lf 139653010710624) (lf 3556941843) (lf 3556941843)) (node (lf 12953575607) (lf 7527082325669036064814) (lf 12953575607) (lf 12953575607)) (node (lf 1876163) (lf 9076536757075279380502) (lf 1876163) (lf 1876163)) (lf 3375437)) (node (node (lf 29140078370853) (lf 7896071233846752313360) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120437257) (lf 1144031965176578100) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908937) (lf 129755660517446) (lf 1908937) (lf 1908937)) (lf 864780748316999696))) (node (node (node (lf 13221798021) (lf 819750794189783086) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 1144019869072097310) (lf 1433647) (lf 1433647)) (node (lf 44535388905489) (lf 90169080578056) (lf 44535388905489) (lf 44535388905489)) (lf 139104664461493)) (node (node (lf 774698310208405636) (lf 139650862964800) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1107989974220161190) (lf 7822203208151649861676) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1549291054145634376) (lf 108861181181966) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 3277079)) (node (node (lf 14429642899) (lf 6346436645261274316816) (lf 14429642899) (lf 14429642899)) (node (lf 581699) (lf 7896071250339426730030) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 107762206408726) (lf 7047258149) (lf 7047258149)) (lf 3293529)) (node (node (lf 30239724216359) (lf 8265096187314162008080) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595131529) (lf 8265096208204882935862) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429720636300764741676) (lf 8560181070686570725444) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 139647640952848))) (node (node (node (lf 11208351879) (lf 878307492533633076) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664227982) (lf 8265105202209998159902) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430150867) (lf 127552476479496) (lf 14430150867) (lf 14430150867)) (lf 140204310192311)) (node (node (lf 96217938911371) (lf 963882476215304227) (lf 96217938911371) (lf 96217938911371)) (node (lf 1564861) (lf 9297978762848117375020) (lf 1564861) (lf 1564861)) (node (lf 16980386013) (lf 8559964871516177481748) (lf 16980386013) (lf 16980386013)) (lf 3309861)) (node (node (lf 10067542152) (lf 8264916043329066860560) (lf 10067542152) (lf 10067542152)) (node (lf 112713432342661) (lf 8265096203806836424750) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003074085041038983332) (lf 127554355527716) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3178857)) (node (node (lf 1384489) (lf 7822176178857304195102) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 8265060184905422045248) (lf 42336231399437) (lf 42336231399437)) (lf 139104127393965) (lf 900827138461597726)))) (node (node (node (node (lf 1204357) (lf 900812295390167080) (lf 1204357) (lf 1204357)) (node (lf 127554691563656) (lf 7527055295275178770462) (lf 127554691563656) (lf 127554691563656)) (node (lf 121509793800333) (lf 8265105225299742343240) (lf 121509793800333) (lf 121509793800333)) (lf 15973843152)) (node (node (lf 110512261177481) (lf 954863182198366262) (lf 110512261177481) (lf 110512261177481)) (node (lf 64324987297813) (lf 8264952085320225423400) (lf 64324987297813) (lf 64324987297813)) (node (lf 990909030104334484) (lf 129751768203276) (lf 990909030104334484) (lf 990909030104334484)) (lf 140204243271870)) (node (node (lf 14026940559) (lf 1008923970718318659) (lf 14026940559) (lf 14026940559)) (node (lf 16980123837) (lf 8265096202707324796972) (lf 16980123837) (lf 16980123837)) (node (lf 193520556818512) (lf 108861583835156) (lf 193520556818512) (lf 193520556818512)) (lf 3506491)) (node (node (lf 1843345) (lf 9297969740255699828752) (lf 1843345) (lf 1843345)) (node (lf 8486466154191170060422) (lf 8265042163909842763828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621353597059760200) (lf 108862791794726) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3383707))) (node (node (node (lf 2483200005) (lf 900827139401121836) (lf 2483200005) (lf 2483200005)) (node (lf 11068532857727317475340) (lf 7527091324072197799966) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12322920481182422974478) (lf 8265105231896812109908) (lf 12322920481182422974478) (lf 12322920481182422974478)) (lf 16443662549)) (node (node (lf 5167521805) (lf 954868679756505152) (lf 5167521805) (lf 5167521805)) (node (lf 7986470967) (lf 9298077839840896450600) (lf 7986470967) (lf 7986470967)) (node (lf 122609976533143) (lf 7305649321597894688782) (lf 122609976533143) (lf 122609976533143)) (lf 3514795)) (node (node (lf 12147925139) (lf 6198817656675055681552) (lf 12147925139) (lf 12147925139)) (node (lf 12819292335) (lf 9297969756748374245422) (lf 12819292335) (lf 12819292335)) (node (lf 1892547) (lf 107762206408726) (lf 1892547) (lf 1892547)) (lf 3359055)) (node (node (lf 95119098552453) (lf 7527172381168909221904) (lf 95119098552453) (lf 95119098552453)) (node (lf 7047094345) (lf 7379562420672666271798) (lf 7047094345) (lf 7047094345)) (node (lf 7449976939) (lf 127557308317776) (lf 7449976939) (lf 7449976939)) (lf 900827137522073616))) (node (node (node (lf 1543577607) (lf 918829986596020270) (lf 1543577607) (lf 1543577607)) (node (lf 11142328842320922066958) (lf 8265042151815214858270) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14027432137) (lf 108860778528776) (lf 14027432137) (lf 14027432137)) (lf 17114783987)) (node (node (lf 918828891648401540) (lf 918844288233209928) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4362526773) (lf 1144009974406823980) (lf 4362526773) (lf 4362526773)) (node (lf 778315) (lf 135249460641806) (lf 778315) (lf 778315)) (lf 3440925)) (node (node (lf 12282159239) (lf 7379454313390888255504) (lf 12282159239) (lf 12282159239)) (node (lf 1630403) (lf 7527172397661583638574) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 9002902903167637831702) (lf 7852564517) (lf 7852564517)) (lf 3440987)) (node (node (lf 96218610196615) (lf 9298122862643030704144) (lf 96218610196615) (lf 96218610196615)) (node (lf 8560226109437932765320) (lf 9298122883533751631926) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127639757) (lf 114362363281476) (lf 139104127639757) (lf 139104127639757)) (lf 878294296917508126))) (node (node (node (lf 13356032135) (lf 954862082686738484) (lf 13356032135) (lf 13356032135)) (node (lf 3691405331) (lf 1144037461258403870) (lf 3691405331) (lf 3691405331)) (node (lf 14430134419) (lf 78074720927756) (lf 14430134419) (lf 14430134419)) (lf 16510779624)) (node (node (lf 783705509597364358) (lf 1008918473160097859) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1564843) (lf 7822284272944942678060) (lf 1564843) (lf 1564843)) (node (lf 1135030266232471756) (lf 91269397528596) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3326247)) (node (node (lf 156134677839884) (lf 6715398548333900709904) (lf 156134677839884) (lf 156134677839884)) (node (lf 117111747289221) (lf 9298122879135705120814) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274535) (lf 8560181053094384680996) (lf 7047274535) (lf 7047274535)) (lf 3342697)) (node (node (lf 2751782921) (lf 1144006674932367390) (lf 2751782921) (lf 2751782921)) (node (lf 59928551661581) (lf 8265096213702441074752) (lf 59928551661581) (lf 59928551661581)) (lf 1648378493627318318) (lf 954870333990141982)))) (node (node (node (node (lf 1204359) (lf 954870334661230632) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 9297942726354516951070) (lf 11745468587) (lf 11745468587)) (node (lf 8707800064226900869260) (lf 1144037464076976200) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16577896691)) (node (node (lf 2885787659) (lf 1008906378532118582) (lf 2885787659) (lf 2885787659)) (node (lf 134702322573461) (lf 8264961092519480180776) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098999269653250196) (lf 7674737324360576057356) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3162371)) (node (node (lf 936828446616682632) (lf 139652339359830) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1135012671898681516) (lf 9298122878036193493036) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 843877) (lf 114359142055956) (lf 843877) (lf 843877)) (lf 3473729)) (node (node (lf 319523) (lf 7822239221555506102288) (lf 319523) (lf 319523)) (node (lf 57729259987013) (lf 8265060178308352278580) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621353596925313064) (lf 114362363281476) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 756694357259911184))) (node (node (node (lf 10000343173) (lf 1008900885470511148) (lf 10000343173) (lf 10000343173)) (node (lf 130304812884133) (lf 9297978755151535980574) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 1144052858045300820) (lf 1712209) (lf 1712209)) (lf 134706483601589)) (node (node (lf 81000834017446539126980612) (lf 963877535526600768) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 30239992635415) (lf 1144030864859627560) (lf 30239992635415) (lf 30239992635415)) (node (lf 999917328870719638) (lf 91268994875406) (lf 999917328870719638) (lf 999917328870719638)) (lf 3358987)) (node (node (lf 14295408773) (lf 7084261372214724771856) (lf 14295408773) (lf 14295408773)) (node (lf 17114325167) (lf 7822239238048180518958) (lf 17114325167) (lf 17114325167)) (node (lf 1925283) (lf 129752439291926) (lf 1925283) (lf 1925283)) (lf 3293523)) (node (node (lf 99517413499013) (lf 9298059812248247402512) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455614661) (lf 8265006136212335362102) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726059) (lf 135253889826896) (lf 15906726059) (lf 15906726059)) (lf 954870333050617872))) (node (node (node (lf 2617368583) (lf 1008913530592428078) (lf 2617368583) (lf 2617368583)) (node (lf 131403384971431) (lf 7896125284738862252062) (lf 131403384971431) (lf 131403384971431)) (node (lf 15101206729) (lf 7305793433487435923464) (lf 15101206729) (lf 15101206729)) (lf 17114783959)) (node (node (lf 3154255887) (lf 1008916274136809507) (lf 3154255887) (lf 3154255887)) (node (lf 171527438237736) (lf 7822230229749414133804) (lf 171527438237736) (lf 171527438237736)) (node (lf 1810643) (lf 8781541969884674048014) (lf 1810643) (lf 1810643)) (lf 3359007)) (node (node (lf 118208171532435) (lf 1144006673992843280) (lf 118208171532435) (lf 118208171532435)) (node (lf 46734412161093) (lf 9298059828740921819182) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 9003056025554968707094) (lf 15638241477) (lf 15638241477)) (lf 3318163)) (node (node (lf 100617059360903) (lf 1144052853481898000) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 7527172407557188288576) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 8781587036667273412678) (lf 15906676941) (lf 15906676941)) (lf 810737553727979550))) (node (node (node (lf 40133315338247) (lf 1008905279020490804) (lf 40133315338247) (lf 40133315338247)) (node (lf 16308936883) (lf 8264916056523206393896) (lf 16308936883) (lf 16308936883)) (node (lf 46734814781461) (lf 8707529812508821061644) (lf 46734814781461) (lf 46734814781461)) (lf 1999080)) (node (node (lf 1187857) (lf 139651668271180) (lf 1187857) (lf 1187857)) (node (lf 4362575925) (lf 1144019870011621420) (lf 4362575925) (lf 4362575925)) (node (lf 6510338079) (lf 8707610881700160389140) (lf 6510338079) (lf 6510338079)) (lf 3457325)) (node (node (lf 1288081174635470870) (lf 7822203192758487072784) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 8412670170696942895236) (lf 1144052855495163950) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6912794663) (lf 9003056033251550101540) (lf 6912794663) (lf 6912794663)) (lf 3285391)) (node (node (lf 7046766629) (lf 7084324430306089467934) (lf 7046766629) (lf 7046766629)) (node (lf 12249124496039062568972) (lf 9298122889031309770816) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 16040911023) (lf 1134996726899245086))))) (node (node (node (node (node (lf 548869) (lf 774711505823563816) (lf 548869) (lf 548869)) (node (lf 128104447402121) (lf 8264916051025648255006) (lf 128104447402121) (lf 128104447402121)) (node (lf 112713566560397) (lf 7822338331533634011208) (lf 112713566560397) (lf 112713566560397)) (lf 16040960233)) (node (node (lf 11342520455) (lf 139650056871988) (lf 11342520455) (lf 11342520455)) (node (lf 1482805) (lf 7895990182247599030312) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 9002749775282748817420) (lf 64327135043605) (lf 64327135043605)) (lf 139104664527037)) (node (node (lf 1224988445433233416) (lf 1008922871206674499) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 499765) (lf 9298059827641410191404) (lf 499765) (lf 499765)) (node (lf 17114603743) (lf 134150351650836) (lf 17114603743) (lf 17114603743)) (lf 3522863)) (node (node (lf 12819095695) (lf 6715425569931664982032) (lf 12819095695) (lf 12819095695)) (node (lf 98531217821732469624815622) (lf 7527136372163099492404) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577847527) (lf 130853024677926) (lf 16577847527) (lf 16577847527)) (lf 3219847))) (node (node (node (lf 1597579) (lf 1134999476013858856) (lf 1597579) (lf 1597579)) (node (lf 15771984011) (lf 7527082316872943042590) (lf 15771984011) (lf 15771984011)) (node (lf 5436432399) (lf 1144030867275546700) (lf 5436432399) (lf 5436432399)) (lf 1108019665060905138)) (node (node (lf 13624270987) (lf 139650191089718) (lf 13624270987) (lf 13624270987)) (node (lf 846776247694688404) (lf 1144019869743185960) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 7986667543) (lf 7305577264003856629774) (lf 7986667543) (lf 7986667543)) (lf 3293443)) (node (node (lf 14161207443) (lf 1135030264486920288) (lf 14161207443) (lf 14161207443)) (node (lf 4228309039) (lf 6715425586424339398702) (lf 4228309039) (lf 4228309039)) (node (lf 1892581) (lf 7231862349700968775702) (lf 1892581) (lf 1892581)) (lf 3195205)) (node (node (lf 1400995) (lf 7379562399781945344016) (lf 1400995) (lf 1400995)) (node (lf 57729259986953) (lf 1144030865664933940) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241481) (lf 1605700) (lf 15638241481) (lf 15638241481)) (lf 810737552788455440))) (node (node (node (lf 13221601413) (lf 139649520001068) (lf 13221601413) (lf 13221601413)) (node (lf 1062952877763674252) (lf 7896071241543333707806) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5436416017) (lf 5460866824533992112136) (lf 5436416017) (lf 5436416017)) (lf 16443547829)) (node (node (lf 112709673787525) (lf 1135012670153392192) (lf 112709673787525) (lf 112709673787525)) (node (lf 135802505322663) (lf 6715398563727063498796) (lf 135802505322663) (lf 135802505322663)) (node (lf 5839167561) (lf 8781397854696597929998) (lf 5839167561) (lf 5839167561)) (lf 3277077)) (node (node (lf 10256777044238822162438) (lf 8264852992934283558928) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953567420) (lf 7379562416274619760686) (lf 12953567420) (lf 12953567420)) (node (lf 7315726437) (lf 7305793441184017317910) (lf 7315726437) (lf 7315726437)) (lf 3178841)) (node (node (lf 8412526037914533249156) (lf 9298077826646756917264) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128106595147913) (lf 7822338321638029361206) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792478797) (lf 1949806) (lf 68726792478797) (lf 68726792478797)) (lf 1134986279256612880))) (node (node (node (lf 11208302727) (lf 819754099167117364) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664260774) (lf 8265096195010743402526) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728595) (lf 108860778528776) (lf 1728595) (lf 1728595)) (lf 140204310421687)) (node (node (lf 96216999387275) (lf 139651400097864) (lf 96216999387275) (lf 96216999387275)) (node (lf 516139) (lf 7379517379178834346028) (lf 516139) (lf 516139)) (node (lf 122060556353738) (lf 82473304375316) (lf 122060556353738) (lf 122060556353738)) (lf 3522847)) (node (node (lf 10134659209) (lf 7527046280379342618640) (lf 10134659209) (lf 10134659209)) (node (lf 97926681115943859833552900) (lf 9298077843139431333934) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 107763145932836) (lf 16443547845) (lf 16443547845)) (lf 3514795)) (node (node (lf 8486285992611741450374) (lf 7084306415907579953182) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15772246155) (lf 1144024269400375360) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590605) (lf 8781695128555888640080) (lf 139104127590605) (lf 139104127590605)) (lf 864777994370547742)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810740302842593320) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044928033423917192) (lf 6715398556030482104350) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912724033677) (lf 8265096218100487585864) (lf 114912724033677) (lf 114912724033677)) (lf 130857723298000)) (node (node (lf 13490004101) (lf 878307492667850806) (lf 13490004101) (lf 13490004101)) (node (lf 3557072917) (lf 7084360464600666636328) (lf 3557072917) (lf 3557072917)) (node (lf 121510330671253) (lf 108861046964236) (lf 121510330671253) (lf 121510330671253)) (lf 139104060407996)) (node (node (lf 1225023080250834952) (lf 139652205142100) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1024061) (lf 8265060173910305767468) (lf 1024061) (lf 1024061)) (node (lf 17114587295) (lf 8560172037099036901396) (lf 17114587295) (lf 17114587295)) (lf 3359035)) (node (node (lf 1581215) (lf 7822230214356251344912) (lf 1581215) (lf 1581215)) (node (lf 1035945575462789314) (lf 9298023803242437673012) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577781927) (lf 107763280150566) (lf 16577781927) (lf 16577781927)) (lf 3473789))) (node (node (node (lf 2483101701) (lf 819749701120606252) (lf 2483101701) (lf 2483101701)) (node (lf 59926403915789) (lf 9297969747952281223198) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449665551) (lf 9298167931624653324364) (lf 7449665551) (lf 7449665551)) (lf 68727329169461)) (node (node (lf 5167489035) (lf 918839882200670272) (lf 5167489035) (lf 5167489035)) (node (lf 1098981675319459988) (lf 8265042157312772997160) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 118211661586583) (lf 82472901722126) (lf 118211661586583) (lf 118211661586583)) (lf 3416479)) (node (node (lf 3556941829) (lf 139654889496700) (lf 3556941829) (lf 3556941829)) (node (lf 12953575599) (lf 7822230230848925761582) (lf 12953575599) (lf 12953575599)) (node (lf 1876131) (lf 91269531746326) (lf 1876131) (lf 1876131)) (lf 3391821)) (node (node (lf 88255274378863047984037892) (lf 8265006115321614434320) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047028805) (lf 9298167918430513791028) (lf 7047028805) (lf 7047028805)) (node (lf 1908905) (lf 130855172161606) (lf 1908905) (lf 1908905)) (lf 864770297789153296))) (node (node (node (lf 7231862348606289805445) (lf 864786796906020910) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 61026049777679) (lf 7527172388865490616350) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750395921) (lf 91268592222216) (lf 53331750395921) (lf 53331750395921)) (lf 139104664330421)) (node (node (lf 918813498284261508) (lf 139650862178368) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1107989974220161174) (lf 7895990184446622285868) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 189121772027976) (lf 114358739402766) (lf 189121772027976) (lf 189121772027976)) (lf 3326231)) (node (node (lf 10671546503) (lf 6420223621556246741008) (lf 10671546503) (lf 10671546503)) (node (lf 614467) (lf 8265006131814288850990) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 7674737329858134196246) (lf 7852630117) (lf 7852630117)) (lf 3342681)) (node (node (lf 30239724199943) (lf 9298113855443775946768) (lf 30239724199943) (lf 30239724199943)) (node (lf 128107132035209) (lf 9298113876334496874550) (lf 128107132035209) (lf 128107132035209)) (node (lf 16980484331) (lf 108864805060676) (lf 16980484331) (lf 16980484331)) (lf 139651064135696))) (node (node (node (lf 13355835527) (lf 900827139937992756) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 9298122870339612098590) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309199059) (lf 5460875833932270125068) (lf 16309199059) (lf 16309199059)) (lf 9372058511608756486326)) (node (node (lf 96217938911367) (lf 963882476215304259) (lf 96217938911367) (lf 96217938911367)) (node (lf 1548467) (lf 1144014372453400620) (lf 1548467) (lf 1548467)) (node (lf 14832804045) (lf 8707538824106122330132) (lf 14832804045) (lf 14832804045)) (lf 3326245)) (node (node (lf 19059081228) (lf 9297933711458680799248) (lf 19059081228) (lf 19059081228)) (node (lf 125908377215173) (lf 9298113871936450363438) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449944167) (lf 1343524) (lf 7449944167) (lf 7449944167)) (lf 3211625)) (node (node (lf 2751782949) (lf 7895963155152276619294) (lf 2751782949) (lf 2751782949)) (node (lf 59928820162629) (lf 9298077853035035983936) (lf 59928820162629) (lf 59928820162629)) (lf 9298226494919463764140) (lf 918821190502998046)))) (node (node (node (node (lf 1335429) (lf 918826693899681832) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 7822203200455068467230) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 9298122893429356281928) (lf 130305886822541) (lf 130305886822541)) (lf 15973810384)) (node (node (lf 13490266249) (lf 954870335600754742) (lf 13490266249) (lf 13490266249)) (node (lf 93091568025196665124454420) (lf 1144013272673321000) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1098999269653364884) (lf 135249326424076) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 140204243140798)) (node (node (lf 9731940489) (lf 1008923977362178134) (lf 9731940489) (lf 9731940489)) (node (lf 12685058221) (lf 9298113870836938735660) (lf 12685058221) (lf 12685058221)) (node (lf 15101321425) (lf 8560226080294565445652) (lf 15101321425) (lf 15101321425)) (lf 3350935)) (node (node (lf 1843393) (lf 1144013271062708240) (lf 1843393) (lf 1843393)) (node (lf 1035945575395639430) (lf 1144024268595068980) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282128667113555558440) (lf 8560226090190170095654) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 734173610343907344))) (node (node (node (lf 4630683653) (lf 918828892922937388) (lf 4630683653) (lf 4630683653)) (node (lf 11068532865973856059404) (lf 7822239229252087496734) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12322920488879407054862) (lf 9298122900026426048596) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 16443662517)) (node (node (lf 42334217707533) (lf 954870336271843392) (lf 42334217707533) (lf 42334217707533)) (node (lf 3691307031) (lf 1144026466813050920) (lf 3691307031) (lf 3691307031)) (node (lf 135804653068439) (lf 8560027918612425900046) (lf 135804653068439) (lf 135804653068439)) (lf 3547567)) (node (node (lf 14295408787) (lf 6346391609265000529936) (lf 14295408787) (lf 14295408787)) (node (lf 12819292319) (lf 1144013273075974190) (lf 12819292319) (lf 12819292319)) (node (lf 1892515) (lf 108861718052886) (lf 1892515) (lf 1892515)) (lf 3408207)) (node (node (lf 125905692598437) (lf 7822320286348798918672) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436416009) (lf 7527136373262611120182) (lf 5436416009) (lf 5436416009)) (node (lf 7315742763) (lf 129756331606096) (lf 7315742763) (lf 7315742763)) (lf 918813493921603600))) (node (node (node (lf 2617319431) (lf 954858784151855150) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567594852366) (lf 9298059819944828796958) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912724066449) (lf 114358336749576) (lf 114912724066449) (lf 114912724066449)) (lf 16577880279)) (node (node (lf 1171471) (lf 954873077803057219) (lf 1171471) (lf 1171471)) (node (lf 3691421737) (lf 7084360466799689891884) (lf 3691421737) (lf 3691421737)) (node (lf 680011) (lf 1163278) (lf 680011) (lf 680011)) (lf 3473693)) (node (node (lf 14429642887) (lf 7527028265980833103888) (lf 14429642887) (lf 14429642887)) (node (lf 1663171) (lf 7822320302841473335342) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 108861718052886) (lf 6778560549) (lf 6778560549)) (lf 3473755)) (node (node (lf 127005338443943) (lf 1144031962760658960) (lf 127005338443943) (lf 127005338443943)) (node (lf 1044945627757707400) (lf 9298167919530025418806) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127639725) (lf 127556503011396) (lf 139104127639725) (lf 139104127639725)) (lf 774708756708950046))) (node (node (node (lf 7305658333200028598407) (lf 954870335466537012) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7717969971) (lf 1144052854421422110) (lf 7717969971) (lf 7717969971)) (node (lf 16309182611) (lf 6051198665889813790732) (lf 16309182611) (lf 16309182611)) (lf 2015476)) (node (node (lf 783713206245908618) (lf 1008918479804039244) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1466539) (lf 7896071249239915102252) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 7305658332095684329492) (lf 1826911) (lf 1826911)) (lf 3326251)) (node (node (lf 1302559) (lf 7084333429808762830864) (lf 1302559) (lf 1302559)) (node (lf 8412670172896167502018) (lf 1144031964773924910) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986864231) (lf 9076689887159191650340) (lf 7986864231) (lf 7986864231)) (lf 3195245)) (node (node (lf 7046766631) (lf 6420241643651337650206) (lf 7046766631) (lf 7046766631)) (node (lf 12249124497688531386436) (lf 9298113881832055013440) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 17114718443) (lf 963859941058854942)))) (node (node (node (node (lf 1335431) (lf 963862690173468712) (lf 1335431) (lf 1335431)) (node (lf 11611234443) (lf 1144009973467299870) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132620) (lf 1144052857239994440) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16443662547)) (node (node (lf 9814001136676590682123) (lf 1008913531129298998) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 103915996881045) (lf 9297978760649094119464) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 114358605185036) (lf 1761367) (lf 1761367)) (lf 3187075)) (node (node (lf 1543675923) (lf 139652338729027) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 1144031964639707180) (lf 1564735) (lf 1564735)) (node (lf 827459) (lf 8707908119275567382548) (lf 827459) (lf 827459)) (lf 3506497)) (node (node (lf 352291) (lf 7896026197850478526480) (lf 352291) (lf 352291)) (node (lf 40136939708425) (lf 9298077846437966217268) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908967) (lf 127556503011396) (lf 1908967) (lf 1908967)) (lf 774708755769425936))) (node (node (node (lf 11074084997) (lf 1008900880973979692) (lf 11074084997) (lf 11074084997)) (node (lf 130303739076749) (lf 1144014371513876510) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436448841) (lf 9298167937122211463254) (lf 5436448841) (lf 5436448841)) (lf 16980549861)) (node (node (lf 95117487743115) (lf 1008911876090232867) (lf 95117487743115) (lf 95117487743115)) (node (lf 65424633159703) (lf 9298167911833444024360) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553951382) (lf 7231871352502177021966) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3178765)) (node (node (lf 14295670933) (lf 7379409277394614468624) (lf 14295670933) (lf 14295670933)) (node (lf 17114325151) (lf 7896026214343152943150) (lf 17114325151) (lf 17114325151)) (node (lf 1990851) (lf 130851950936086) (lf 1990851) (lf 1990851)) (lf 3342675)) (node (node (lf 125906229502117) (lf 1144024266179149840) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595147973) (lf 1144019870682710070) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 1704016) (lf 16040943819) (lf 16040943819)) (lf 963849490866135056))) (node (node (node (lf 2617434119) (lf 1135002774548742190) (lf 2617434119) (lf 2617434119)) (node (lf 131403384971407) (lf 8265060166213724373022) (lf 131403384971407) (lf 131403384971407)) (node (lf 123709085524113) (lf 8560172030501967134728) (lf 123709085524113) (lf 123709085524113)) (lf 17114783927)) (node (node (lf 25840603750411) (lf 1008916280780783688) (lf 25840603750411) (lf 25840603750411)) (node (lf 171528109342760) (lf 8264952087519248678956) (lf 171528109342760) (lf 171528109342760)) (node (lf 1810635) (lf 8560226076996030562318) (lf 1810635) (lf 1810635)) (lf 3408159)) (node (node (lf 100615985488007) (lf 6420241635954756255760) (lf 100615985488007) (lf 100615985488007)) (node (lf 97926681115943860034904130) (lf 1144024268192415790) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241445) (lf 91270471270436) (lf 15638241445) (lf 15638241445)) (lf 3375457)) (node (node (lf 127005875364007) (lf 6346436652957855711262) (lf 127005875364007) (lf 127005875364007)) (node (lf 630859) (lf 7822320312737077985344) (lf 630859) (lf 630859)) (node (lf 15906676909) (lf 114362497499206) (lf 15906676909) (lf 15906676909)) (lf 810734798842003486))) (node (node (node (lf 40134926016521) (lf 1008913530995081268) (lf 40134926016521) (lf 40134926016521)) (node (lf 12282388627) (lf 9297933724652820332584) (lf 12282388627) (lf 12282388627)) (node (lf 64327135158293) (lf 82472767504396) (lf 64327135158293) (lf 64327135158293)) (lf 2072701)) (node (node (lf 9346855575561) (lf 139651667558467) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362575917) (lf 7527172396562072010796) (lf 4362575917) (lf 4362575917)) (node (lf 778327) (lf 107762072190996) (lf 778327) (lf 778327)) (lf 3359023)) (node (node (lf 1288081174635470862) (lf 7895990169053459496976) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 8412670172895966150788) (lf 7084369478396991160372) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 107763280150566) (lf 16040927463) (lf 16040927463)) (lf 3482023)) (node (node (lf 57727112224777) (lf 7379472335485979164702) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724082885) (lf 1144031965981884480) (lf 114912724082885) (lf 114912724082885)) (lf 17114718383) (lf 1134993975838007326))))) (node (node (node (node (node (lf 286727) (lf 878296496611885096) (lf 286727) (lf 286727)) (node (lf 128104447385737) (lf 9297933719155262193694) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886871693) (lf 8265060189303468556360) (lf 130305886871693) (lf 130305886871693)) (lf 16040960209)) (node (node (lf 13490004103) (lf 139651064430644) (lf 13490004103) (lf 13490004103)) (node (lf 3557187621) (lf 8264925063722461151272) (lf 3557187621) (lf 3557187621)) (node (lf 134704470319301) (lf 90169349013516) (lf 134704470319301) (lf 134704470319301)) (lf 139104597410012)) (node (node (lf 10035389073414974177288) (lf 1008922877850550356) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8389107765) (lf 1144024268058198060) (lf 8389107765) (lf 8389107765)) (node (lf 15101321375) (lf 1212436) (lf 15101321375) (lf 15101321375)) (lf 3424565)) (node (node (lf 14966579343) (lf 7084360451406527102992) (lf 14966579343) (lf 14966579343)) (node (lf 127008023060679) (lf 7822284277342989189172) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911047) (lf 135251071254566) (lf 16040911047) (lf 16040911047)) (lf 3375485))) (node (node (node (lf 1335443) (lf 139649252352040) (lf 1335443) (lf 1335443)) (node (lf 8633859947400709554314) (lf 7822230222052832739358) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449747527) (lf 8265105227498765598796) (lf 7449747527) (lf 7449747527)) (lf 2007157)) (node (node (lf 909820592747806859) (lf 900825483422752832) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1098981675319574692) (lf 7527172394363048755240) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 47834326425623) (lf 8559955861018387841038) (lf 47834326425623) (lf 47834326425623)) (lf 3318163)) (node (node (lf 945853788350218387) (lf 139653010448480) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4228309023) (lf 7084360467899201519662) (lf 4228309023) (lf 4228309023)) (node (lf 1925349) (lf 7305649325995941199894) (lf 1925349) (lf 1925349)) (lf 3342661)) (node (node (lf 1466531) (lf 7527136352371890192400) (lf 1466531) (lf 1466531)) (node (lf 5436416069) (lf 8265105214304626065460) (lf 5436416069) (lf 5436416069)) (node (lf 15638241449) (lf 114362497499206) (lf 15638241449) (lf 15638241449)) (lf 819744752043212816))) (node (node (node (lf 11074183301) (lf 139651064365100) (lf 11074183301) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 8265006123018195828766) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223377) (lf 76974940848136) (lf 6510223377) (lf 6510223377)) (lf 16443416757)) (node (node (lf 112711552868493) (lf 1135012667535679552) (lf 112711552868493) (lf 112711552868493)) (node (lf 135801968320663) (lf 7084333445201925619756) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510272585) (lf 91268994875406) (lf 6510272585) (lf 6510272585)) (lf 3293461)) (node (node (lf 10671546515) (lf 9297870661063897497616) (lf 10671546515) (lf 10671546515)) (node (lf 1597507) (lf 7527136368864564609070) (lf 1597507) (lf 1597507)) (node (lf 7852597349) (lf 8560172038198548529174) (lf 7852597349) (lf 7852597349)) (lf 3211609)) (node (node (lf 8412526040113556504708) (lf 1144026465202438160) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107132035269) (lf 8265060179407863906358) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792429613) (lf 2015350) (lf 68726792429613) (lf 68726792429613)) (lf 1135014318145765392))) (node (node (node (lf 13355786375) (lf 864790095440904244) (lf 13355786375) (lf 13355786375)) (node (lf 1071952929991475342) (lf 9298113863140357341214) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5839167571) (lf 8560226073697495678984) (lf 5839167571) (lf 5839167571)) (lf 135805995245751)) (node (node (lf 96216999387271) (lf 954875276826345539) (lf 96216999387271) (lf 96216999387271)) (node (lf 417835) (lf 7822239236948668891180) (lf 417835) (lf 417835)) (node (lf 15101305045) (lf 7305586274501646270484) (lf 15101305045) (lf 15101305045)) (lf 3195173)) (node (node (lf 1237129) (lf 7822194185559232315408) (lf 1237129) (lf 1237129)) (node (lf 117111747322053) (lf 1144026467215704110) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 108862657576996) (lf 16443547813) (lf 16443547813)) (lf 3539297)) (node (node (lf 8486322021408760414342) (lf 7379454321087469649950) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053954476615417994) (lf 7822338327135587500096) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127590573) (lf 127557308317776) (lf 139104127590573) (lf 139104127590573)) (lf 900809546275553310)))) (node (node (node (node (lf 1106053) (lf 819747502097350696) (lf 1106053) (lf 1106053)) (node (lf 1044928033423917192) (lf 7084333437505344225310) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 121510062301325) (lf 9298113886230101524552) (lf 121510062301325) (lf 121510062301325)) (lf 15973843176)) (node (node (lf 11342585993) (lf 918834384642531382) (lf 11342585993) (lf 11342585993)) (node (lf 7852171301) (lf 7527082322370501181480) (lf 7852171301) (lf 7852171301)) (node (lf 134704470204565) (lf 114358605185036) (lf 134704470204565) (lf 134704470204565)) (lf 1139544861982818492)) (node (node (lf 9731956877) (lf 139652204494915) (lf 9731956877) (lf 9731956877)) (node (lf 12953559221) (lf 9298077842039919706156) (lf 12953559221) (lf 12953559221)) (node (lf 1144037465621446814) (lf 107762072190996) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3391803)) (node (node (lf 1843359) (lf 7896017190651223769104) (lf 1843359) (lf 1843359)) (node (lf 963880284776317062) (lf 1144019870548492340) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15503777959) (lf 8560181054193896308774) (lf 15503777959) (lf 15503777959)) (lf 3506557))) (node (node (node (lf 1409392645) (lf 864785697394393132) (lf 1409392645) (lf 1409392645)) (node (lf 11068316684945203691532) (lf 1144013272002232350) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12322920488879407054918) (lf 1144037464345411660) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 13724904574675183108148)) (node (node (lf 1140957189) (lf 918841539252813888) (lf 1140957189) (lf 1140957189)) (node (lf 1499191) (lf 1144024267789762600) (lf 1499191) (lf 1499191)) (node (lf 135804116164759) (lf 90169483231246) (lf 135804116164759) (lf 135804116164759)) (lf 3449251)) (node (node (lf 5704687637) (lf 139654889177155) (lf 5704687637) (lf 5704687637)) (node (lf 12953575583) (lf 7896017207143898185774) (lf 12953575583) (lf 12953575583)) (node (lf 1925351) (lf 7305658333195195957270) (lf 1925351) (lf 1925351)) (lf 3457357)) (node (node (lf 88255274414891845003001860) (lf 9298023783451228373008) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4899512329) (lf 1144037462734798900) (lf 4899512329) (lf 4899512329)) (node (lf 15638012073) (lf 135253218738246) (lf 15638012073) (lf 15638012073)) (lf 878307490117713936))) (node (node (node (lf 1105927) (lf 864786790463569966) (lf 1105927) (lf 1105927)) (node (lf 11142112669538808283150) (lf 7822320294045380313118) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 53331750363153) (lf 91268592222216) (lf 53331750363153) (lf 53331750363153)) (lf 9298262528114529304756)) (node (node (lf 918828891648401546) (lf 139651064528960) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1107986125593821334) (lf 8264925065921484406828) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 189122443133000) (lf 127552879132686) (lf 189122443133000) (lf 189122443133000)) (lf 3375389)) (node (node (lf 12282224791) (lf 6641584550441164013584) (lf 12282224791) (lf 12282224791)) (node (lf 680003) (lf 9298023799943902789678) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 8560181045397803286550) (lf 7315693637) (lf 7315693637)) (lf 3359067)) (node (node (lf 88859811120682653817520134) (lf 1144030863249014800) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1044949476249747652) (lf 1144030865799151670) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906726093) (lf 8560226106682844512324) (lf 15906726093) (lf 15906726093)) (lf 756694358199435294))) (node (node (node (lf 11208417415) (lf 918833290969448500) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 1144031963700183070) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 6051171644292049518604) (lf 14295916691) (lf 14295916691)) (lf 16577896681)) (node (node (lf 6420178585566483398790) (lf 963882483530252364) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1548459) (lf 7379562415175108132908) (lf 1548459) (lf 1548459)) (node (lf 16980353237) (lf 8560027921910960783380) (lf 16980353237) (lf 16980353237)) (lf 3162407)) (node (node (lf 19059408916) (lf 1144008873016131600) (lf 19059408916) (lf 19059408916)) (node (lf 117111478853765) (lf 1144030865262280750) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986815079) (lf 8707745998485074772004) (lf 7986815079) (lf 7986815079)) (lf 3260777)) (node (node (lf 22542605918217) (lf 8264898036627138740254) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388872717) (lf 1144026468423663680) (lf 44535388872717) (lf 44535388872717)) (lf 1957999) (lf 954852741804097566)))) (node (node (node (node (lf 1597573) (lf 954855490918711336) (lf 1597573) (lf 1597573)) (node (lf 3154485291) (lf 7895990176750040891422) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132676) (lf 1144031966518755400) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 15839592656)) (node (node (lf 7379454313395251101828) (lf 963870381587324982) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 99517816152213) (lf 7084369471799921393704) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098995421161226388) (lf 1146892) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 140203706269886)) (node (node (lf 14026940557) (lf 1135024764781297750) (lf 14026940557) (lf 14026940557)) (node (lf 16980091061) (lf 1144030865128063020) (lf 16980091061) (lf 16980091061)) (node (lf 15101305041) (lf 8707800032884510294036) (lf 15101305041) (lf 15101305041)) (lf 3375425)) (node (node (lf 123158188507280) (lf 7379517363785671557136) (lf 123158188507280) (lf 123158188507280)) (node (lf 1646665) (lf 7822338320538517733428) (lf 1646665) (lf 1646665)) (node (lf 13282128667113555558440) (lf 9003056034351061729318) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 711647910458277904))) (node (node (node (lf 4630814725) (lf 918828887084392492) (lf 4630814725) (lf 4630814725)) (node (lf 11068532865973856010252) (lf 7896026205547059920926) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12322920488879407022094) (lf 9298167936022699835476) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 139104664576213)) (node (node (lf 42334217674757) (lf 963875884313002048) (lf 42334217674757) (lf 42334217674757)) (node (lf 7986405415) (lf 7896161319033439420456) (lf 7986405415) (lf 7986405415)) (node (lf 135804116066455) (lf 8781388847497343172622) (lf 135804116066455) (lf 135804116066455)) (lf 3383707)) (node (node (lf 117110136283283) (lf 6420178585559972954128) (lf 117110136283283) (lf 117110136283283)) (node (lf 17114325175) (lf 7379517380278345973806) (lf 17114325175) (lf 17114325175)) (node (lf 1990891) (lf 114359276273686) (lf 1990891) (lf 1990891)) (lf 3457359)) (node (node (lf 99517145063557) (lf 7896107262643771342864) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729796874249) (lf 7822284278442500816950) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 130855843250256) (lf 16040960235) (lf 16040960235)) (lf 918841536031588368))) (node (node (node (lf 4764803079) (lf 954870335063883822) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594819598) (lf 1144024267118673950) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15101206733) (lf 127552476479496) (lf 15101206733) (lf 15101206733)) (lf 16577880247)) (node (node (lf 25840603766799) (lf 954873085252239432) (lf 25840603766799) (lf 25840603766799)) (node (lf 4362526761) (lf 7379508371979579588652) (lf 4362526761) (lf 4362526761)) (node (lf 190221820510282) (lf 7674737325460087685134) (lf 190221820510282) (lf 190221820510282)) (lf 3490077)) (node (node (lf 14429905047) (lf 7822176171160722800656) (lf 14429905047) (lf 14429905047)) (node (lf 1728707) (lf 7896107279136445759534) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 114359276273686) (lf 15906709733) (lf 15906709733)) (lf 3490139)) (node (node (lf 100616656707719) (lf 9298167898639304491024) (lf 100616656707719) (lf 100616656707719)) (node (lf 1044949476249747592) (lf 1144037462869016630) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 130307900154029) (lf 9003074065242245660740) (lf 130307900154029) (lf 130307900154029)) (lf 783713201077731358))) (node (node (node (lf 1122313) (lf 963869282075697204) (lf 1122313) (lf 1122313)) (node (lf 12282405043) (lf 7084324435803647606824) (lf 12282405043) (lf 12282405043)) (node (lf 8929188018558074372242) (lf 81373255860236) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16510779624)) (node (node (lf 783713206245908614) (lf 1135019267223158860) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 104466222563498) (lf 8265006130714777223212) (lf 104466222563498) (lf 104466222563498)) (node (lf 6510338135) (lf 7674593213570546450452) (lf 6510338135) (lf 6510338135)) (lf 3375405)) (node (node (lf 1288063580368977934) (lf 7379481334988652527632) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 7822338331541218279556) (lf 9298167915131978907694) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927751) (lf 108862657576996) (lf 7449927751) (lf 7449927751)) (lf 3342701)) (node (node (lf 57727112241161) (lf 6641602572536254922782) (lf 57727112241161) (lf 57727112241161)) (node (lf 12248998395249496195084) (lf 1144030866470240320) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 16040943791) (lf 963857187447791646)))) (node (node (node (node (lf 1597575) (lf 1008898686447255592) (lf 1597575) (lf 1597575)) (node (lf 15772000427) (lf 6715425577628246376478) (lf 15772000427) (lf 15772000427)) (node (lf 8707854107422429315212) (lf 7896161338824648720460) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443662515)) (node (node (lf 9597722763) (lf 1135007172595253302) (lf 9597722763) (lf 9597722763)) (node (lf 134702859460773) (lf 7822284270745919422504) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839151127) (lf 6051198666989325418510) (lf 5839151127) (lf 5839151127)) (lf 3219847)) (node (node (lf 3422740499) (lf 139652339621974) (lf 3422740499) (lf 3422740499)) (node (lf 4362592311) (lf 9298167914032467279916) (lf 4362592311) (lf 4362592311)) (node (lf 876647) (lf 9003056024455457079316) (lf 876647) (lf 876647)) (lf 3522881)) (node (node (lf 417827) (lf 8264961079325340647440) (lf 417827) (lf 417827)) (node (lf 5436416071) (lf 1144026467618357300) (lf 5436416071) (lf 5436416071)) (node (lf 15638257865) (lf 129755526299716) (lf 15638257865) (lf 15638257865)) (lf 774698305241579536))) (node (node (node (lf 13221568645) (lf 1008913530458210348) (lf 13221568645) (lf 13221568645)) (node (lf 846771849111306380) (lf 7379562407478526738462) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510223437) (lf 1144037465016500310) (lf 6510223437) (lf 6510223437)) (lf 16980549845)) (node (node (lf 112709673787531) (lf 1008911880586788928) (lf 112709673787531) (lf 112709673787531)) (node (lf 135801968418983) (lf 1144037461929492520) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108003719927611542) (lf 7305658328797149446158) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3408145)) (node (node (lf 954862087049461892) (lf 7526983229984559317008) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9371810785588483047582) (lf 8264961095818015064110) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1990819) (lf 134150485868566) (lf 1990819) (lf 1990819)) (lf 3359063)) (node (node (lf 6641602578041397330052) (lf 7822338300747308433424) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 110514274869385) (lf 7527172402059630149686) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 130857453863016) (lf 16040943787) (lf 16040943787)) (lf 963849490866397200))) (node (node (node (lf 4764917767) (lf 1135002771931029550) (lf 4764917767) (lf 4764917767)) (node (lf 105015105872015) (lf 9298077834343338311710) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027399313) (lf 107761266884616) (lf 14027399313) (lf 14027399313)) (lf 16577781975)) (node (node (lf 25840603750407) (lf 1135017065582231619) (lf 25840603750407) (lf 25840603750407)) (node (lf 516157) (lf 9297969755648862617644) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 127552879132686) (lf 1827027) (lf 1827027)) (lf 3440927)) (node (node (lf 118209782210711) (lf 6641602564839673528336) (lf 118209782210711) (lf 118209782210711)) (node (lf 97926090784102505085681668) (lf 7822338317239982850094) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443613413) (lf 7305658340891777351716) (lf 16443613413) (lf 16443613413)) (lf 3408225)) (node (node (lf 127005338427527) (lf 6420223629252828135454) (lf 127005338427527) (lf 127005338427527)) (node (lf 876619) (lf 7896107289032050409536) (lf 876619) (lf 876619)) (node (lf 16980484301) (lf 8781695123058330501190) (lf 16980484301) (lf 16980484301)) (lf 819744752982736926))) (node (node (node (lf 9740205152083120300038) (lf 1135006073083625524) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 16308953267) (lf 1144008874626744360) (lf 16308953267) (lf 16308953267)) (node (lf 7852433477) (lf 7674521151578461880332) (lf 7852433477) (lf 7852433477)) (lf 1711436585663037500)) (node (node (lf 44531361898509) (lf 139651668533324) (lf 44531361898509) (lf 44531361898509)) (node (lf 532541) (lf 7822320301741961707564) (lf 532541) (lf 532541)) (node (lf 6376054815) (lf 108861583835156) (lf 6376054815) (lf 6376054815)) (lf 3408175)) (node (node (lf 10551960982613777367054) (lf 8264925050528321617936) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1630279) (lf 7822239241346715402292) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 108862791794726) (lf 16577798375) (lf 16577798375)) (lf 3309941)) (node (node (lf 7046766601) (lf 7527046288075924013086) (lf 7046766601) (lf 7046766601)) (node (lf 130306155323595) (lf 9298167925027583557696) (lf 130306155323595) (lf 130306155323595)) (lf 140203773485231) (lf 139648916766750))))))
set_option maxRecDepth 524288 in
private def p28529 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x604077802102c212746a1469f85660abc02980570d3e34d415782b30d3e014c02a804f1c9a34b234fc0fb02c61a7c35686ec8e6f1d1c373c7850dcd1bb603c807b00aa015c028804f197e32940d181e9090216242c18cdb06be336234fc04f1c9a0d4c03c807b01f60154028804f0012000435586ad1942330c240854906be0d8c66287250b0e1a7c1ca8747093a1332356c18101e91aae1e085958b020ffa0d6c12105ed001e2b68549000e00043568597016a1dcc0d686ab0dd915be240835f801200042a4856d1cd10ace15782b30e6e0d7c07d818f08c60ce403c807b00a6015402b8051009e002400380010e7e34d46968cad06a60f040d182611a7234f42a4856d0b2a1db434f86e70e4a0d841b183f3016a120423f8d3b035a339469f8d23008e157c15181c7047615ba39bc10300f61cda736c5491cd3165c71683629a8712040598e368e6f0d64029805500ae01dc02780090002369c69b8d8106a6058c0d1858f1a020ffc1ca81e709020f6424e82031ad215542668e3306c50d7e159807900f603ec029805500ae0144027873708c6399428b851502c636c40278353071e0ffc2c0835e8e6f014c39b8d429c171dbc669c77b0e91187e30f82828e6f0abc02b81630e6e145c28a8db100f201ec07d805500a2013c1a983c106be05841ca80210b1e03c465d435f81f6127425b84ad0166013c66984e506be340e05280f099a7334c68142b38206014c02a805700a2013c1598e0b1cd139ae1a9838e9cd31cfc69b4e0b80a6015402b8051009e114c732873f830205446658e5119750ace05882b287ff0d4c1c842b38566040c054873700f603ec1ac805500ae0144027873f07fe369c3588d8087ff013c02b805500a601441ac873f1cca13a428a8e0b1cd6086c1ff8e691c45399669a83531cc939ae02b804f1b620d4c1c784ad09c939a602b804f05d638546d883911cc7161c2c782649c172bbc17f8e0a8e6f0acc399c0fb032d1ac61a98e6285670634054807b02060acc05880b300a2014c3588e3d0e6d1ac673487330d6139a6029805500ae013c6d38d371b020d4c2c7839502c612746808cd3890238da358c05100ae014c0ca86b109a6114c5818cd313f9399e14c85670c3e193a730c1b300551cde0ca89ff1cc22c32399c3110bc6388a358c73302ee1b8435887370a0210c2399c7331409396601081608db7396436d4e6182ee13ec3ea4e5b8862390e72286e09c7b0cb43624cd382ee1f5672186da86bf0d7c669456f843606040758d351a5a00ac2c782f70ba20a042a0435f8ade38ba159c10300f201ec029805500ae014403b804f06be1f541938325063e03ec0548e3d147e279450780b113f6086c70b82b31cb628840b181970166290422883671a0204bc5214e4f83d216242c686989c7b393c71e83511cc2399669a8d2d1cc7163c1c84e61830205441c78cca9cbf16340f349dd834607a23eac0b1031a02cc18e82b30d8a0c9c18e89ff13fa27741b4836706d6396c50081630faa397618783448fab1f544fb81c7025e084c1e38d00856736641a982b29c7b393c72d81811c79396e69b83bb1a69393e66481811a6538f666683bb19950ace6cc8d7d1a66163c1598395096e368a1afc327063e040c03d8051009e0d6471e835f01f602a4059818f147e290439fc4510e7e33341f180f086bf38f407d81971c7a0d7c18f810300f6014c02a805700a2013c059873311862f845f58e5b195a332c65d81511c9d396e0c084531a6d39663c9875c827704d409d802a9c7b065471e4e57843609a271ec05100ae040c1af80b1064e0c743998e3c9cab13b4249473389f210c472187329ca70d4c1ca4e5186a6393e2c783949c9b068c2c781e89c93178c7244e3d8d8a0634502473f89d2114420c46c586220d1235bc5df1c791ab62b68e2e89ab1e4c39943eb8ef61b121efc4e908310d7e03d83eb0d5a0d7c24082df02060c9426984d507be0acc39f86b70d9e05ba39fc05300ae014400480010e661cfc21b84a9099e1d143a3869d0d3e1de439285f30a360d821afc00900021344719835e9c7f1e1439246d18b1e079a356c3eb09aa134c16f810300f6014c02b82b30a261d743af86b70d5a1cfc3688e3e9c9717bc21b4e4988a6106a723ce190ebd391635887368df31e2c37c4e438d6e1d742894e418f121d7a357c6af0e8538fe2548e37090205ba71ec4f1083d38ee1888e229c7316c41ec4e37801200041af8e35899a38ce39287850e8d38c62d886789c5f0024000854906c2165c716c7250f0a1db2715c21b04c938a6359878e9c4f02a42e18e229c4b06940d382f69c47086c1224e21863217ac3474e1f80c6025c00880f09c3b1ac436081089c371c6470cc78b0da1385e0d88315047d38561aa835709c938461858df69c17258c4fe8e111c15384e09486270929384606c89fc9c1f09dc7044e0d81b2382e2808e009c13086c18a82f69c0f1e2438c4e0586420c7c59b471f8aca0dea377c7830ddd03d607a801901ed1ad635a871e8e0b1ad438247018efa1c0237ec7930df9380e23584948f131e2c3c44e0186460d0c0be8dff8e2e37f63c986da8dc71d943714dfb864237e617f86d7868602c438e81710d671acc36b4df7816205c46fac1091be71b443c586be9be313e42894def85fe05ba6f6c4fb064605ea6f5c3e1082d) (q (ReplayFast.packedGroup 6 0x1b3438a874c9ccb198c25f437b86a20dea391c035090204741b181450e461b263c186c88e4b0ad40e744d18e4a12043c2874709a138de08e8144882706040784405882610142724e2f895613926ddc04101990b163298540857f0afc16282f683cf068c0f340818006051203fc07f000202026dcce190db936de11182f69b6b03cc0c580f89b5b138420b4dab8b0a19b4260c5370c0512fe25f84df09811ac603986b09b0b11ac25e4d4d8c3615942a04d4389020d8a38fc3510e3d0b462c5806707250b3e16782f105a1152e0cc854a9a7f1a543014d3d8ae601740e7438d86a60e323bdc19b023a0ad40e781450de31bc4365c77b0d950ab6036839085570ab417682aa8da301cc3684d3b82a2142c25e4d399a722e341858ad49a730c0417d82fd15bd34de26c8d31866e1a52691c65d009d341e0d08043037d277e06c80db13bd340605a861f0b9208d43c686fb8efa1bea679c569038d336e24484e4998b027c0654cc18c0618420f4c335067207a265fc333059132f60d18cad8b1a07a2651c35109ce13a41be4ca18482092410e80cc8ef3027c066477388da18923b6c09f01e11d260d2821d00551cfe00e85408e17068c2c485408e131bbc3b546218a821884272436186920d82376c3490a920ea41b0461d8c3a13922a5c28d0a9600cc0d746df8a920eb42cb46c78c9a1a2a357c3dd07ed1ab60a8850b0311034e286833d0d2d033e067801101a51aae276836708311a9e284866b0d291a8e19480e302f91a7e2d584530c2d192619083bc8c77192431b85408c3f0c2c2e486828c330c0427b85f38a260d0c2d9c7630eca1c722bac3310a0a1a542c2831309d61a342db81208a8f14142a3456f89de18fc347454786621a5a245c6af0dbd0e56241816e856713c434641218d161a3430d855f0a8103de024837680f7008400d850b01e101e62de83e680ab01c402a40578ca61a5426f862480ab0d4c25b858b0729014e19d869880a3156c1ba40078566014c00380571a69013e19b8692800f0acc0818053000e34da004c6a70d8d001e02a80070566014c6964007800e163c0d183530566014c02a805700a2013c6568e651a7a1aac1ca83bb04c234cc72681e50566014c03d849d1a8633940288cad009e03ec13080f30146008400880f7030e061403b8213093a002415f82f7053a181c09f8d3b08f20fcc71b4009859a12f413b846b027d001e2c78353056603ec029805500ae01440278cad1cca1aac1ca83bb1a721274699812101e6004401082b300a601ec03c8d390ade33942b68009000e11e423f8d231a7e0a8c09f41218566014c0288cad00f201ec12c825f0ada068c7178009000e350c1f9847f1a46339469d8d3f008e0a8c2af81c5038e074411d82f70242187a243c4870916139225ac511032d0ace02b82b31b61002600480011cd912be276841c8813191c33b435f8faa05e2159c16305660d4c081807900f603ec02a8051009e360467985f309021aac6c1835f1a86361424e869e877b0c041a142dd8dce1c22159c58f05ba0acc08184091b360144666858f034601e403d80fb00ee013c72681e704c20ef4109804b1b6636dc2b6818106a60e54681849d096612b427286110b321b0c3b784790d461d2426642dd86a6013c16e438f86a60b760ab8394856703ec028804f05660b741c78cc885bb0144159858f00f60d4c0278395093a058c6a18ca28567163c1a982b300f201ec07d804f03021ab468183ff072a09841dd84b3096e12b42048da31b42139428b86ab1b3a15d40c081970682166416e876f0ef61c2a204c04f0b1e0d4c1ca849d00f6058c6a18d068567040c02980570566102469a80531a6e014c02a8d2d00a6013c2c786ed1a65102608180570a8e369c02a80570a8e35fc2a380fb00ae014420486ad199510262a3805700a2332c13082590496015c2a3816319fe0acc6cc83511b5a06040d182af00f201ec07d80a9009e03c468180110042058420483c70ab6160c30c837906f6079c205846b092a080c6d585c11ace090c2a0828d045a18ec56b4409893a015c1a882af00ee013c6d4856d095e102425a8daf0b6636ac2b0840b06fa11e42cc8e0b0999102620484e4895f0d44257846b1b5e16cc6d5856108160df2204c49d06a2068c26d8409097216340f3859904261dbc2b486a306fa1d2423c84cc8a8f0acc157810301f60154028804f0a8e393439f86ad19811cfe1578e4d01f61ab465e838f87760d4c1ff838f0a4a14bc25984ad0c3213941fe83e700220de230cc5170812118a2a3c5470566040c02a86191b011b0e2b0841106f9186607d805500a2013c2f9c3531afa32ec1dd818101e2340c1ff838f0022149425984ad06f20dec27684e48a8f0acc081807900f603ec028807702c617cc666804f0b1e366c68085471b660ef61de83fe8b231e14361454784c236dc0c082af009e068c2c781e704961644109856900960d4c02783951a06127425984b7095a36ec27285b31b6a10441be8479091613346dc874b0522151c30c862f0d4e1dfa2f9c2b30be51bb61dd83fe8d3b15a402583788be7013c2c783ff077636922d9c5750a8a16cc2cb876b0d3a1de42f9469f8b0e0e52159c2b3055e040c029805500ae013c34f86ed1a9a393469846ed8206015c0b18da7020601ec07d805500a2013c7268cc119ee) (ReplayFast.packedGroup 6 0x138c20e43f58e2a0fd2786c13d09293c2e2758eec9e1315941bc4f078b12078a782c5fd0676099403582689e0711bc0934f0183de360a77fc0e704c53bf628080e302fd3bee11f856303893be61868ef78b861a0a77ac1b1054d3bce23584ba9de3189c1544eef810a084a776c5e10d193bae2f180c704893ba672184349dcf162c1c64ee58d1a170c1fc4ee38a02050c1c08e5b02fd3b866dc816e9dbf0bd41204edd88d6124276dc2f304813b6676783f69daf0c0c05c8ed5825e05ca769c58303c53b461fc8ecf8e5e1b52766c58b1cf91c5638a878e9d97159c0e04ec987ce1392763c5c90c3e02e43c6872f07f13b1624a8ec389221d6602487589d83011c0df4ebf83a2098a75ece4508613aee2ae81c09d7307040df8525001e079275bc0711cd53ad636086e09d67120401a8e3506c53ac62ae8eaf807a070a3a8c3c50ea1166e035859a9ce301a473881609d5b027c08780f29d5701b473c457780d615da36fc5730dbd3aa638b83429d3715a474d4ea7801e0712752c56900961d52751c1e51c1e079a750c4b31ca53a7e2b4804b06f93a760508078844f16fc1134e9b80960dea64fc01107cd0fae1f58198882701a420943c78ab60f1c206478180921e02206c0450819104e08984128407080c64f4e99893a394a74bc0710b293a562aa8360878316041e04e93827a0aa2748c3e10b810b7613b82cc85b70b7416d43eb87d604c21e0c3c105593a3e2c781e49d1b00d414681989ca3159c0e24d2b84ee0ccc1664cb989b212f265bc52507fd32d618a8e229967031c20d4cb18296049a655c55d0385327e2c1855d0eab079c0f281c51c1e070a394c56903891c8e17982448e1315a40e1439180ce0e42374c03d037d1b2e033859487d70fac3744421807e0f2c04b441b88361374210461d8bc618422cdc2610b1227722bbc2610ea9146e2518d2a80b7016c03287090a363944659451b8e12016c2cd8397012a146c65b857702ce32ac02f84a30c3a1ca4365806502d2327c71b82af0572079c2c68cb88a3702541a58065072e16240f382af02d2059c64f8cab00be128c71b86cb0e52187428d85710e4632d41e58cb08c3b017c30e4e8986560d1235dc6fb0d751c2674487089acf09fc3b947098e12359a745c2230a811e0e247837c8e13016c0328e5088531e0c693405b995e3a242cd8d6902ce016c1e28d6680b710a46ae875700b60e5c6b383bf0e1235aa376c3ed0dd93a262148d689d0f334c3944d2589d61a1a670c5871ca51c9602e87248ed71c4c36744d189a21c82384c5990ed61bbc0b485730e4a34943848ce09c9f139c2494df789d2105a6bac137024d0fbe01883ee9a9b00fc6a1c55b06f134ae2508d2a9a0309f4093479389da1e2e24984e308311e0e25184a51ae9166e657877d1ad210a46b345998b36146c2cc4781891e1c7a3bec0671cd51d4603387508ed314340c4476587c6029a3b1c44313dd0fbe1f786ec8eb719ec30d86788eb315841bc47579ad607d46ae47558b120792006c3eb00190e4e2c783928ea316041c944779c2a11da3a7c3091bed1d2e1858d008d5f068c727440d86a210322bac3511a99151e2ba8546835f10fc3574199833206ba1aec34906b90d961a48364870b0d2c1c24721875a350a372c7210dc91b6639086d88e231d9438847318eca1d8a38ac7650e61086638a82188d531c5435446b98e2a1ae237ac75b0de91a963ad86a48e7b1d6c3a5472f8efa1cba360c77d0d811c1e3c087068e1f1e2c38746a18f161a82396c78b0e591c4e3c98712813b1e4c04e469b8f061a6a291c7690a45135e3ac84d68e771d5426b47138e9e135a388c75709ad1c3e3a884d688d31cf423446f58e7611a2174c71305d11aee38882e88d431c3c17442198dea086204ec6bb01390036350800c8d371a6c00646a58d4a0032354c6a900193a162c3838c85a30d4c16842ad86a60ab20f4c1a303d133ce0d08cf280f30d5403c46a38a021a8a2a5c1fb0a9503de1a880f68d870d44361405186a20142113c1a5044d07960d181e483c7068c0f143e786aa0f9a0e3c1a1038d07160d081c4838306840e041c38342070a0f0c1a303c10dde1a8837686fb0d441be439386a60e4a141c1a7050506fe0d081be9d070c34340437986a20de21bac35106e91b3603786cc9ceb162c73a46a7866e1a9a726c0731c991a761a8869c9c4313c4710440d881a0de2740c2f505e60b2a73fc46b097138b60a3802a839f16340e74709875a38b20e7c61b0cd9066e2b9819b0e12073a124c29b05ed090e12182ef049134f61df83fe8de301740cd8e370de234f273ec06707fd350e01a8d429cf7019c73cc58707fd383e1998e0e8de71c54379472583ea1c9272fc3e30839014e28480529c5b00d436f8e2d1a851c2638485968d9b068c1638e5e828b1b340a24d43869215246a1475382ea065a30ec34b0ea511de30e84e5024a11da66dc48d19b50d8e1a483628e4b066c2b98724995b01bc0d182c719591d4e25183848e87135c3a187810ea539de0368e529c5f01cc72844b1896238ba73ac35300e212dc1c9477b80ba1dea739c4ed09291e16246816a8eeb1e143ba4e71804203e2386c7930e1a0ba2737c11d090200d40984e6d862e0a921c8c3530b020f141c846d183461b4224dc663059d125e24b84db093539a6188823e8d9b))) (q (q (ReplayFast.packedGroup 6 0x1bde37b856aa01f19942a04fed8bfa086c19d82691c563c14069901301e21db400882030485381e0e8809504211bde5d68b8b0dee3fb459885c317160c0470386489fdb170c43c887d201e40547dc86dd0ca619643968f1d1ef62b745cd80b507f311041fc46f797160c048079027166240a456e82171fda1bdc7f8869f17353fc62e48ff09fdb37f437e90111fda196c80e8a2aa0532e2c2d5887d0cf2194c32e8b8120520b5c5495029812a183c10982110bea06d438550278b56404a812c21f1d21408e74190218252189c24b501f81523a5280ec0d7174e406e27f817ca0330c8c0be501781b238027f6cfed01a540562fe833b1faa1a5c51584f501b205f27f6c5ef1fd9404e2fe860ea0233ee47e98b310d4628aa807c32106462cc47ea8a2a8ad715ac5d7474b8602187c3a5879105ca403635a8342a0170cd417b5009843e17027ffc6e51fa13fde13b8fcc9fdb036c12a4fc1828613fc0bd4f3f89c6105a493c13d092d15ae6218c01060216ac2b585c31ffe1a0c3c6878f0f221bec35986b5124e2afc324834316f20b9418f8bd704ee074477a820b1e7e2c82493c5ab1256249c16b8bd70cee3f6c7dd8c2e8ad730041808fed1fee3f04590856b17ae0c7c36b50019c323d6a7fbcc01157e15ac16b8bd68ad73fb42d58677060224ac49382770cae400459080b11eb637ec36a8e190db22de437d87190f220d0c30f82e5185e08bc0d482a70ad60bbc7f98fe71d213fb62d583010c8a18d47fb87910d6a19247f68b78a00f09dc802c14f059915ae1b4856aa0070d9c24b5001862a09dc77887191c1e19245bc4fff86023fdc3c787910d661ad4324834316f20c7c5eb8e0f1ffb3d6c5904ffb8a823fcc0ee82ca9ff304a40b74ff78c4e1a027fac1a904653fce32b86610a813fc605a82349fdf1bf438b4fed9256249c7f5cfe70c1d3fa618a81bd043609027f3c5f70bf61502771c3271dc513461d684d09e6b0cdc79a4fe5887e0fe236fc1f50dbd3bd618a8ef48deb0d3c37a4469869e11a210cc19d04313f8e1848f829f970c5c7e54e95861a05c201bc0371d293f862c38ea09e530c2c7944fb38ac63eca3c1c5650f051c2602587089e830c4c7a04eb1840e3ac26a6c3cb1a990e4e039839299e7012c6794fdf867618040ea8e2a9de30c3470c878902de3bc47414fdd83a232fa7edc6570cc23dea698c5051a613f6627484570a313f5e0ea85fb1c553f562fe80d29e2f143419e8699029e3c5c3b44eb582fa3ad4085400d813200bc0064ebf86663afa7e9c50d067a1a527e8c3dd09ad3f3e26c84df1e1b191c7864fcd829e0cd41644fcb8c821a227e3c2f505da06c41204fc1862a06c476f8ef49f7f0cf4198833b168a28fc4d28fc117c21a8c36e8e191f8e13a42758fbe9f8f0cc419e8a3f06762d1435186e10d823f045f08505134a3f1c06b8519087604227e3c331134a3f047e38be09f930bcc17585e304893f1e28285190662115c0598bda9f8b196c33a4fc380d632f27e0c33d066212d22f5c5eb05653efe5f18bdb1f7b0c347ddc0b302e13ee619d85fd0d250b1632c82c49f6f0cf428680d30d2a17e41624769867a1da27dac31f042e0ba4158c2b1049d3ece021823d038d3ec6201841109c93ebe2af8f8c8f0701243c14fad87961b2a7d5ccaf197607bc624419b856a066a7d4c63f0d1503e603480f88e7f007c39f410f821e1db2746c5551d193e9e02c8e369f4b0dfc1ea43eb8aa60a4c1f54fa38072025a7d0c06b01f13e7e18686829d1f01cc7474f9d8db21e44341400d801a04c27cdc65b09711dee2bd877a9f33036c50b4f9782ae198c1664f95936602e44b14f9392aa02e44a54f918c6218927b6c0471ed93e3e05c895c9f1b16dc3854f8b86a20d4c1ea4f898a5e17b27c3c96301662bf27c2c58303c91b1e27783170d8d3a962c780731d493e0e05c81709f0307441084f7f827a05aa7bec5ad02d6011c1094f7b8b9e176c2a04f7986ae0d4c25d4f778ac2157c2484f758a16198c0af84bc9ee716f42724f71834a068c131436b88a60dac1ec4f5d88a6177c278846b06ce3d742488deb0c753dbe23584929edb0a8c7a84f6b844209a27b4c35106aa105a325c5d90b9a150231cc6390c9615027b3c4f717f93d961ec83d10b02394a7b1c44709f23d867ad8f5f9c8e144a7aec59f070e0f3a11bc4e309c212f2119c23705c608ca7adc309016205c21d5c4fb14950ea61d583a918d50ede6e98c5f076e37527acc1d104cd3d5e2dc83e69eab023c7924f2b85fa3caa77fc2ef05d6074c77f4f538a6e193a7a8c567038d3d3e2d6867884d7196c284869484cf09ac17982669da30f747684f4d8bbe105a7a5c1d1059d3d262fe8f429e6b19ac79a4f4783a23d1674082649e870cec34b4f4189d61a3279fc1a904613cf62c681e29e7711cc0934f3986261a3279bc06b03c13cd60ab82cc9de304a4778462d86123b5c31686d90f223ca2798cf3104a907062b181c09e67197434a4f318dc61c0a797c6fd04a93cb60e085670ac61a3a795c21704693ca62e4867e9e4f17f46914f258b5a084a1fcc3dd07f13c8e320868a9e43076c65f4f1f8d4a148a78ec5dd0ba2150278dc6271d053c66183862d0d013c2e18c8f0a817b030c05e4f178aee0b3a05ec0bd00553c5613b82a89e27138420e4e079c0e1a0a788c4951e1f) (ReplayFast.packedGroup 6 0x2c7a37bc09b17aa0b5c55e89210dee16b482f4921924a248407d8fb7032d43062f182429f6f034c2fa8fb6a17f409c06c8e1ca17b072c10b824ea1770bfc19090b9a1263eea85bcdb91f7542d670a8120a16736e481350af86761804132858d202941fe27890ae9feb1a3c15585c31fe941ee83f907b202942c683e8716a10b07447e64f0584363f542fe90591e0a421482050af85fe3eec7ad8b0ca15b177c15950ab85fe3eea854c323204d429e1808e0ca11305541c484be8f1b1e34794504d8e2e37f481345759d36051e26d84e3083d026e0a380fb0aea026c13b81d11ffb3f340cb409b81360c048268bd70dae3ff2839c5ad0c1d413682681468daf0c7c849457581f619f414285750136051c36b8f2718362afc7fe8b2100fa1b5405886c1088a043236bc6d7209b03ec826506182ce1da40cb505984360cec2fe8fb920aa16347154ef78f123bda7f7c0a91c131a0c7148e94913b1e2470c8e950d0602a42e18cb484331364789409b828e0864125809b063e16d67078bd68433051c2fe833b1c56068c211821b20820c54125809b06460c7c7078a39113a40540828e090b1a06ec13d8f1d0481051e0a3821916f2192438c8e191ff908660a38b790b6a086278fc21f05ed06f618a81bd0c8a0a9a2dac321062a09dc2da41779bfa1bf40bb870c8433411410c830106861c6470c81471ff93aa62f786109c5b035c53948bd8602423a2e3c5ab0ced15e60a68e2c81370c0404d4219a08a0c042e3809b86860c5411487190af238643c48e951f763a0c341809b0a9a08622e3c3010c921c6470c8ff90c921c643c481470602171c36b46ff80c6025a36bcbd705ae2afa2e3c315036222f22dac3011e3e0d0a10ad09302dd051e07d85b50cfa0a142ba85ef028e085439982771f9a053c0e4876901aa416419082571fde192210ac733208a051c180821501b61b5c567421d8e320d0a10ac0fb028e19f4142857520b216d419e9045028e17e42fa85ef20ca425c37f883a828f03ec18a814704ee08720a3c7330b6a17e42fa80fb0cfa0a142ba850d067a051c10a8b590b8e196c69f45c7888a216c19e83151c4a14342fc85f50bde0c045b8838109fa10dc39a8e1902de04a469f90730589051e19e83151c4a16d428685f90bea0354819818920b641840a385c704f641cc2a045c7862a0bdc15281bb0e91085682283011d520cf418a8e250a1a41ec82285f90bea17bc37e8255042a0bdc13d85c72112150484bc6450b4619ea844c89d05ae208a839c1bd0c8a0aaa82ccacf16b2406e222874e9e3f3bc438c4e1d9c3a1b82777c1471e0522f615282ab1f8e1dde31390888def16b42f8c1b10b8e3bbc65e45c78b5a06c410545b581a61cca10cc5b504321ddc2e545798e321c5c778826f0e1915ae194817c884709e47044275861a0736827816e820b03b4839409d837604e4155402d8ad6425c2ba86f70ad62eec57b802d169a3f5452380d90a024162016c8c1117a036c1928217061602c43a78f5b0d9e1b5437e870d0d821bec127825504e609d40828235045e15e40e685f10846171c016809d1e3d3fb606b8329203508760cb83371f9a053c17b8769043a01ac07946f78aea1bdc7f6856aa14b3eec827ce291d053fb645f88c30b5619ec33c86470c8a18d432d8659058a2fcc78e8bf9043e17d474884671fda13f40698beb169a291c7ff86a28aeb1bdc2b5904f212e15d40cb4f2b9e56428e37d86d4a14303543b4509f88a6187283cc1bb0ef115d619e850d060216ac83280d30cf617d42fc907b0c4e19142ba8315053e20ec7ad86d90f223ca433f85c30b561a7c10590788aeb3f4c32d80d30bf20cf483286450bea1cfc72985ab0a1a389482185750312059c1ea509d9076150410b885aa087034c2fc85f51f6e1cfc821509b9de21b7284cc06f03c91bfe10b86fea12f16ac84ac65d0cf1424e70d8342a12313b48144e078b5e381a847cdfd1d5142361b3841aa1171c2424b50898b8619fa843c0d90e9d42163b68e16a10705040b550818b6e090283fccad0d5e01ac3b4507d9bfa1a8a83dc59b0d5e01bc0c4501fa03e0bd4778501fa03e091283ccbc705ae2ac237fc25520021bfa83bc36920593a2e17a82ef1d1541d617a82ef054d41ce075802aa0e30254109506f826600aa836c5b10cf541ae13d86248b5316a482f5069854e0aa4833c047038520fe18f8342907720ec41f8540a0cb09ec31a8056a0c71a0c806d00d0f21014e32d8052a0c314340a68188a0b7143482d505f8c8a19ca82ec3151c12389413d8540a0b7058c0c44f3f89da0d9c79f84909e63169430b42bb8d460ca47984177849e0aec0bb50599eb60c9c82c86ce9f3b0c2c7ce8f5aa0b337f40be4f8386161724341878f0d663e0a807c669201d415e816800f007e394c1eb505584ca41241345053808a0f62745ce251d160bda828c043198941161909044a09f15ac826cfd5032d412e03683d4a09301ac0f350478b561852822c31f167d410e01280f2a0830cec72b503f84f60bda81ec35106a60f3a81dc14302ed40e617b8e25043e150281bc0db01b2286281ac1bd048540ce06d885aa063386474a443587ba036c22084fd086940be022837ca05b0f641e780671ca540ae03281e0a0530d9c20b502781b214040be501d8376090a80ac50d067a1a62808c6010a81)) (q (ReplayFast.packedGroup 6 0x44de88984e30d5544d632186330bfd44ce01e816a85270a4c74151318c8619ea897c305025e05ba713c30d1c321e247134fc1864e3f02713ce951c4e1a0a394c04b0e5144b670c878902de0a44741512ba2562e0416c8bbaa2570b5416b8b8aa253190c2a0512781523f1e1868fc71d293946122824100863942892c60b0cf1448e0118015019940461ab8351092101060218041054908c617e82308bff17fc80851218b5e084a11ac2fd0469447e64482b518f944768828688a237009400b80caa2330c5c32684ef0d1d026e0b4809aa22f13b420f84e30931026e04d803d054900de1cb8036a22b11ac889c3671ca93c062ce8f00a21f06940d18264a21309a4132806b0ed93dc60788f7081370a9488481c2805b443c07d809b005a065c7ea8c00a22309dc32286351ff5057623584ed06ce12420acc15d02b200aa887c30f21b600b2886c327204d43d613482630b12079a85ac3171e45089e0518226989343d462480fd0202323a159c4f10566174c85a510b88e61392863c2fd068523d619a90c691e323c447a802a9e670cdc7995109854a159c154500b84ee402a883c6e305d14416153856320d108ce05a85c90465440e105821300ca2772880c09521f316bc1085037842e08ba80dc65d059907362d5867a805b00b481b901b039a026c18b90ad17d6036c87c501b81362d320e6c1cd01362bda016d037039a0a1407d809b17fe2d3457b802d17c2036c80d50ff89da105a87ec50b02be062287dc32517ad43e6220874ea1ef41f43675037831a40da879c627209f413c7ad503781f603d481b8cd4a1df16b430b50eda14608ba158c6dd0dc21a8438082b0a1d307ec6c14fc78db23f1a872c331068943762fc86929ff317d47fc50d9864e42ca869c50d1c2942be2208df29e0316343394df381b604226b5cdf3021907de0fb8d6b1e02315a0fbd0af03ee07f46ae4f2182a63c82868c2f50532090285acfd301a614342c290b49db73b6c1a250cb98b236240f78d6ca15f312c0f88c4ca0d70df474f8045047d417618a81bb21b936ee2f0860e839b24840e6416d816605b20e6c1cd1b760cb419c87329b7707346dd8331067a1cca824d0490db21e4478d4dbb9b764172824c1291deb0c340b74e2d8b3a19e26ddc1cd06563bd417982f1062a03ec71681b11c2e090415285e31b7600644ee81690b06084a77ac1cd05e20c5477a8e2d839a0cac7168bd69d4711c432a863520d538b60e6832f157e3a8c66a8e2d16f13a8e0e6832b01aa3a8c5bc4ef58362434c1044ea3839643620e6d0ed01f6434477a9049215e065c0e68ea2a15f43b482ed0cb1801412686590ed11863bd482e8e2a9d47086c8578e0f1d4641240378768913b0c3444e503384ee0b22802cc5900c633527fbc0d721dd3fbe05490e49c130c347044fc78f2219fa79bd03318b13bd686580fb21da3fdc79b900503b2065c18a82771e3e3bd40d890cb117e230c7e3814f04263fbc1665005a1da03ec0cb90cb21da3fdc83d8c009e6f03ec8748f37032e4014035806f0ed23002802c27703ca16348024f37969a2a8c0f18f370b06036c8794ff7a19643b487b8bbb01f63fdc0cb50f7a1ee06c41048fc78362434418a81691f8e0a9287bd0cb21da2a8c5a681cb1b1131266248c7102063332879d0f3189143a6815806504ee43a287acc49188e03fc62a50f383fe333a7f7c61b0ab215020e6c1b1062a0c347e38ef5054a189c09481cc9f8f0c3417a8fc71c2e170c7f750f185ea0912873c14121cd43be07a8cbaa1db0c541a250eb8906003214bc29705ed43a60f2858d02ce0b32873c12902d543963598e94a1c709dc32e82caa1c316c410750df8d82042a86ec039047d436e1968344a1b3362479b8cd4a1af3c1c79e8692a1ab01940f3505d9fd217dc2fd905ca1a705a415250d1a1962ffc18a83450662310a2cbc3970b2d433e109820b219b019465e50cb8682026a864c65d1fa53fa62ee8fe8a18f198c0af82cca18b0fc434150c382ce12ea84ecf3d1c9a078403784be9e2313b4788507f89da380a83dc50d067a41ea82fc7190c91416e1808680a08b19ac34c5043862e42b2819cc9701fa33527fcc5cf1d213fd6323813d05551bde38686cf1eb51b5e2c2866c8b6b424c7fc42558362090a04dc255013616d437b8b2105fa0c5c32080b10dae1c647fa8bd704ee0aa41538ff903521b5437d822f05ca0d0a7fac6410dee2c8436b871905fa20fa36bc0b105fa0c5c70c86f920fe3fe47fa45b584aa026c37b85b50c82388461782ff0dae3eea37bc641062e1a2c26c8f488137095404d80fb18860cec37b82770cba0b3479ac14f032d3c162d583d68def026c5ea831f05fe1bdc10e9001163d1bde04d8255188603ec78242558136095413b86f70c820c5c154812910b62de417f83210429216e32e8d370d151bde6218b77066e3cd432e8321187a0b34165814f039229c406b8fed0dc237f43808717049e0b8c1a14255a08a1bdc12a8b7910b637ec590485b85fe190471090b9185d095607d86f70c820c5c345905f1f9641142ec907f0d9e1bf412a81971fa60cf482d86531c4a410a12acfcb0b9a176432083170d16136415582a903420bc413d86950d2e196416285ef213a216c8198254a0bf1bdc490c5e11f951bde04d8c4316ee1bdc49041b98c8a06e415549219bf6) (ReplayFast.packedGroup 6 0x48e46324421884248d401f800f072e48dc62c83a31b61490692083a3076a3772920cc69073e319291fd2331bba48f61d38dcca46b10841cb800f246e48d291dc28f1523120c5485235a46a36c291bc57f07fd1086210923718b20ebc6d25239875e373291bc397084248dc62c83b50b460dec1bc84ed1b7a0ff46d884b11dcd48de1d18c589f5b0e641d18c5e884310847d6923587323692919c37f073e48ca7d6cdb10afe0e5c73e442188423eb216dc2b505b53eb67d68db0a00b07b46c44421872e0e7c2108dbc885b10742718f0c8843168c1bc80770c1211642109005085a37123a1c743095148ce6e983991bb948c670c8ef49b27139c2484d8d9b260e646c6522f89c61374248522d8a063bca915c4e7092248a626f8518a44f05a424b4fa3a40a3e8a912c4ed0921488e03281e49db70c4476d4d7789d236b428c4d719aee0e646b8522189ce380a90fcef51b7205ea749c2771d2545462ef90fc8ba743f47e985d322a1487618990aca4370cec34951b38b020e32774c0e31dd12aae182816e874b2aac1d883a51b313a9e0f181e10a4a3a9a57cc2ff15f140ee18c91b29fc30c9c81d4eef826a3bba7dac0711fc11c0e3818fb49efb022c7be521986420c7c5a15217854e1e04152521586161a02845c30902e130d60ab8e64982b04f4323908b1fe92be61848af8981f30d460a84c3181d30d626384c91869484e90788d90986235a908c019001e0342907c4c70992240a658c1331961360662a81ef1b01483662881f31af9482e27d84f714dd48262b2837ca3cf479c49b520781ae15aa902c019001e032a8efd1df0a25480e5b684c316e540be5fa84c317f52ade20a902e844b08942e04aab9b3a0e746d44aa9956e2aa42618aaa956f13242638ab6a4030bfc2f9439b98ae31441cd8c52a3ff138c26e8494a3fb0c240b751fb97ca13245fb51f785e20bac1535079834247da76fc315048241e41224af9861a2be2020c0cd03763b7c0204d7588de35d2531c4c714c54346022837a813b0c540dd809d21a20a928fcc2ff02e147de0d28240a3b33a6c20d4cb188e632c28e4d1d92392254a8fac69d06ea03dc2b282aaa3e731540f98d808abb15642ae82a69bff37fc86351f197de02cc4d850d1862a43428f7d1ef1269478e0d091e2a3df3f8c49f435f89f60d7a45bcfc1116d47b65208fe313f50316062802a9aeb09e46ba453b8a5a14ec2f651eb8ac63aba658c27919613e262928f88a3d30c8c1a151e792e63f044be51e59eee17b281cc3152071478e0d18208a3c338647f1506f8ac20dd2817c561205d00ee01d906e8ccb0cdc3329178a3bf1b6c0bd51dd816202e449f51db830205aa8ecc44f089225526c1d1d91b0607fc62651d983e607d462b51d784f204cc09351d582a212ea034c06900c605aa8e9c627201b0c04806905aa3a313ec19191cf8a261b6c0be51cd864219248638a06a397113c2268b52a393113455351c785fa0c044b651b9811e16848dc51c5a25e470e6dc8fc08037006c007813ea25318cc89451c19fc646fe70d90c685670cf415950fd89de43f28dec32314e5048e091818880df01bc25d4d078e120704683841aa37706ac6b6517f861a38643c48e950d0602a48bf415382a6076c16751b983b208428dbc563038d048e09182f6a25744ac54d8a9305a62a8a8b6d16d17590b068c191ac82470b0409146bb80221aea8dac011001e03c2310ce150c4146ce2f391b18c7a1a22682c28f051a3412159ce250565048e09191aca35f06dc0458208a35b188c1414ed5860a3b528d5c1ab154546a62778490a34f052412e46a98c8e3a4a117c6a9045e05ca8d2c141197d420e841817aa3473b2c0e08688a3430c4c744519f86263ea28cec24d1b11466e1808682a32b19548ca519998ae0e8462951978caa197c78e51958cbe3dea8c9c58b0c41464636e918f842e0c0c350518d8a4a158c88144c18a621302706c2ff1c1917ae18c85eaa16f42dc8134f71804600747b84293852605ba8c5c1b5048546260da820aa30f16b410840ef804600740775185814a0f9a8c1c021003603ca8c0c65b1b09436686c8fbaa2ff170c1214499825212628bec66b1b0945ee2f08e510d1145e613f82caa2ef07441998e2aa2eb0a0417b51738042004c066517185fe0d0a85cc2ff217145be31f8e20a28b05bc7418129228945b61698bd49c5344bc7148f18a2d7003c1be51698366022c1095167860a0d0a8b2c1a10346082a8b1c1b50c9d458633186789f5313bc7d4515f81e606228aec27d0599456e3c386cf060a05bc1458e82a2b3177c34351578a1636128aac31f17ad454e04a816aa2a3179416246b786a20d5488d86b68bcb13c42f2510985de4422173c20b05ce08428a7c63f0ce945360a787688bcb17948a5c63d0d0d411619b9044a29318fc33d50fd8c7e1a1a35dc00f01e50a2619a90fc845f0a3414486bb045d1aa618186a8a28f37fc7e04fdd9fba3afa8a2c6271c053f7617a8fdc84df085c190824f0d4207241378fcca2870b4c5eb512d861a44b212ec27d1fb9089e12e82268d531b3c36a870d0df60a1a173c03d1ea10a1e1738287045d04b6095812d0d513c5e32e8f16a283090489fc043227b15740e2513b84fe1dce319877284af409c172822e84a7095c1728252a273198c0ab849b1d1e12fa846c4532119)))) (q (q (q (ReplayFast.packedGroup 6 0xd540c888d71191237622387ae91af110c46b48af915e10fc22381910f6d22be21f88ae91b30cd4803435786a60d5c46c48c386321784344487586323bb21aac45909e20d52411c8ef040a2374937882310ea0b64461492b8b563e2a15dc21701c60aea493c4ef124b178479c487590ea249418990e5125521d633e8874922b17f413449078322025a481c30f1e2923c613b8337203523be1028f7911b923a619582c8917716ac30b483391a602e441948b5888e1f1a44ac0d706523ad2446c33721c521f60a08dec890b191c49342db8f66230c10288a906a60d442d583d505b613bc24288c885b713643d988c306a60d5c45a84c305b51eee102901111511ece3dd85ab0f650d561aa83511e99215e27587eb8a0a14623ddc7bb0f67449c102885711d2238478585190a0e064c3f58833003e00943d980f1223603640588c7290af13ac41dc02911c11eee1a9835108b60f3a20fc64f0cf50d1e28184ba85b7430c45d420780522322102c347072e007c00b88571076107c0f5834706a60d443dd8dcd075a059c0b48de31aaa344c10382051ae2363414682db1d191eee0f5835306a20e641d08dd502ce05a41028d4b1a1e1dec6c6441f898e127420f87bb0f8221d6014892490d736a41d68d9890af0d4c1a8923e90a3140c28c483b8232025a41cc50909c920c61cc83a118b91f0631f87c090370c3c87247c186a20d5c8d447bba41e245426289068a731424477451789f60c9c8ef402991ae00a420fc35306aa0d441ab923f0a2e1454272402986a20d4c014841f11ae48f41a98da6883f235c1a8923284ab0e9c1cc8c608053107c29c8255120e0c34014801f002e0d4401281190f8205a472a849711e2189c852441f91ae0d1e1a983511f59095629c843b06a220c441d875f1c321e2477a8e951d063e7c09480a90c4e170c88b8911087614e4418883b0ebe386474a80a90f123e7c2e18ef502520d447418627222e0d1c3dd8f5b10720d5420f84d911ae0e5c00f801704aa025c40d807d103614cc00f8f3320b222544ee88570396313a12acf9f0b863a0c12a829110e920ee46b8513098e13d472a890311de2442418c34711ae0e5c23147f39db23ef21a3c4590a7210ec0c5819109f2144c3ae875f1bfa38643c48ef51d060a4470c8e951dea0c341a8834720461fca1a3ce19068e1a8c418817d01c220ea418c32706462234457886b10a2383c7f18830907705ec08e800d0e7f06740cf86a08a73235c26485388a7b0c3c86d4539a4b238a421d85390a6614ac014801f002e14f41a8802523aa21f408b811908b223c41ee8f9b0b86172441d82550486208c39f920c9f370fd47cf48d791ae12146c988e9120e38a47bcd01123a93da623d871291d3235c474835306a211747bc48e9a4ba496400b802511ae3da40668d9324ae23a43dd80b308b632726c9cd931f36121492887c111ae0d4c014801f002e0d4401284ed11e23ef42d586d907aa1e447418627244d494646b9011a0220d4c1a8811924a140461a9835108be0f427cdc35106ae498a72ac35106ae3954824901091df0d4c1ab8f9a890b495c6f888ef090a235c1a8875f1c321e2474a8f9f0152170c229841a91df4974477875f1c321e2474a83f31f3d23be92b8df0890b495c242851309ea23ba242d25d06a21d7c242926691df0d4c1ab851309ee23bc7cd88fea4bb49a492b925d11ae0c34014801f002e0d44012927124be408c3af8df108be23c43e083dd1f763b660598ed8a4bf49c492f926924ae497446b830d120e23a427c85130ebe117c70c8fbb0f7549c6934845311ad40462769010a4df0d4c1a885b1012a0f5292fd26911ae114c23c925724ba19f4279925f09f2144c3af926d9c321e2477a926b89063a0a92fd26924ae497446b835106ae117c8ea8e29120e497c8085269a07a235a933d02311d1499670c875f1be1497692e91278a2e449a92ec3511ba53da62288f68a4af235c21d903c9ed313a47b451d58f8200b443e50ff88760d4c1a883d1088e10fc04887b6a04738643c490231de93de604883d091b3142c8ea48d7a4ba237487f87b3088e497446e835324ae144c7bc84f509f613dc46b87eb11b2054477950ffa4ba237487f92570a2613ec0c587eaa4af495c3af50ffa4ba23741a98357087610fc4698f6921fe136425c865b11c9498e92f8490890b38643c48ef5090a3a0a92ec19324b9364e1a8835709ce364c92fd0490925497692e925f11a549860948274a4bf13a48938f68a4bb1ecc186801706a200941f480b31f76033436c87911d06189c6c988d724b232626c9c35106ae364a70ac5051c293de623c925724261d7c28984f509f63de40a887ea9ed30d541a88f690832170c92dc0a91c11496623f848104e9449e28a8e14a1ff0d541a88357242613b424890ff0832189c2e19126a4af1e2470c83511d063bd431381290906125c46b486d91c2235c714886ca0a712141b240398072414a39fc1a30a821cfc00b875487370e941cd525583f636ca929c65f097149462d583cea07b16ac81e524f955e116c55f519386a6464a926c581042115362c3860286bb153423f83ed06b9492e00c83e6a493118422b9247819e325a922c5652441490e19184fb0be548e606c844723a13c8e18b84eb1e4548de38c92359c321e241ca8e82884316b42104fad9f5a) (ReplayFast.packedGroup 6 0x1f9a3fac0150046032c2f591228fdf16b48b2451b89d63f6422b85df1e2510a628d84288fcf21bc0d181a1112222c41758fa90fde06543f182d305b21f7c3e7849b0fea13143f3809521c122c60ca87e305a60b643ef87cf034e068c164816723c5224643788b1032606544868d3104d6224445b82d306463eba448c8571a62065436e8e1911223f6e87e860b22912436458819310de3c2c0ca890d11960b4c451490d802a008c06587c909d6068c00e81a705920b2c0b391e3121a19bc343860b01e23122486c1a3034207dc41348b190de0bac7d4831d032a064c48687ab216622c2486c86f05f60bac7d4831d212624327dbd0270f9122de45b8888921b2244698912f1219224645882d3225e2242458d12f11613ebe81387a68937055c24d486f832a063c0c988670fb61e9419190b303261e947ad90ab10dd3eae31f8e0290df20ac2f5886e9f4b14248c04f8d816220127c5c6590ca6192c87e4f7b8b9a3dec34b84d909c21a3417785c09ef70bac179868d09ba1702027c911009d082604581b304111a662fe869898b709a44778262906310fc49f43a5805a26e212ac3a504aa20c462d4f7984d2443c0824f5d84161d5c4024f598032003c0664f4d890a1a747fa4f1d8402435278ac13d24413bb619091c09dd30c8c847920699ff13f42228381086d339667284a319fd180632c86012435041e1ee84410d821cbc722810707ee10c403b83591f491b6e36d835082b711cc0ad84bc9d6b03d46384e8d89f6481a745c30120c539fe70c8789228939866fe8dec9cab14243484e139c321e2477a8e130d01361e28284eb0d2a371434b4d2d9dd21a8a311c57f0c46150215cc2b9056a361a15bcd41056e34b270ec08d010e00aa70ac68b09b21a5471282c48c9b19347014dd5862e190488e4dcd8a5e09dc298852511a537162c2868d0b6e0482698c65d1a61364e0368e6a9b1b16dc2c385409b03106c6798d6880af3ea487e82ed05d6015c34985f90c9535c618091e8801b3bd40068e949aab140c73f45d38a0611ac92943e78b7202841f34017802e174a6a5c017207100ee00b803a9a7b005c8944159802e05622bcc0170af1344e00b91949977005c8cb4ca1802e44422ffc0170bfd327600b9134820b005c0824931802e3a2a48fc0171f6d244600b900e858b005c16248ff802e3f6a477c0171f19239600b8fae91c3005c78e48d3802e3fea467c0171fcd232600b8fea910f005c7f9413b802e04ea325c0170c95211e00b8f5c9047005c7bd4639802e18e205ec01701791d2600b87488e17005c385463b802e18ea2a3c0170a8d048600b81208a83005c2a0402b802e00aa401c5090cb61a423e6c0671a791f1e01f837680b71bfc02d47c195b602e45cb47b7983a2e547148c108f6729545118e29149d0796032852503c91e864ae80d913e91e66130860286a7045c0674351888e37c2103d09302e107c600b82450482027c73040c585ea0bbc1524029802e02fc062401fa25e280200bc7b3104607c401487cd002e007c40183230f66208c46487988053005c17f80290122007c40187b31046005c1a9835107a210ec921402991ca005c00f88030f66208c2218806803f234c1038511003e00a43e089308f33005c295c2ff06af111c2f94207831e081c1ab8823123e130c4884207831e007a00bc017119e081c0f88822840f23bc00b8206803f007c41143558cc63d2a102c5050d21010619b8696804b33548ce8dc4802f005c0ca8cbb1045005e102831106aa14ac00b80251b76178490e804103221e82020c311032201043cc47a18b5a071465047998e460d1235bc45f208d08160c8818d040a10ec0ca8823108e1e6401484fb0f8e1e8435b88e10f6d211e0c682050876065441181f1108e200c27d8f608eaf1d5c0f690e8907716ac33c483386621a4a102d03d040a20cc90e883a9067065441188ff110e23fc1028017004a03444198c9c91ff36f40ca90ff104523766c08d6886ab0d54469c7b31045221e21f844311a50d560f8835511fe10fc6de81f1110e181c7e588dc910f07c446e860721fa10ec0f88887122249948974d0f835632021aac355197707c446e4caf9c32422a639c323218d24ae06a89158152046a477c4eb1c290ea61d483b691c33d7c7f148dd805224c2464c4fb100522be70e817c90db0c8c8b8480785fe490a29cc31f0c3107c6436801f8a72201c0f883410a22007c0128fd501e641844958205005223843e0921290db07c440383410969201e40387c1202214e490948078a724044909820511911f662fe8f588fa70cec48a47bb86420d0a1aac3550bd61ada3d7c43f0a250b6e19e826a83e307c40c882da8a6737f47e042db8f7607c645785330a56007c00b80250f5e21b416d80f111ba201c3e98c4f03ca1f6406d8ccd1976206c0e28caf1f5607c404b83cd199d202e06d874e900f007c01280f101b2313c477880b0d461b7470c8f5b100e317618890e4989f0cc448a82ef21c923be8728533003e079429580170622070c65781ed1975237625a82db831a0b6c86948a9a0021b72436c86d24de22a246bc50d067a3f548af48a9840a22a2436c52b002e4394188830f038e21b42d7907090db43941878313040a21b4464cd9311c11ebe3d780290f8e22d618990e4915f22bc46488dd243a00a445a48c9915e)) (q (ReplayFast.packedGroup 6 0x1c62462c1a5034239a408147aba16219221dbc65d0f550ec605c8f2b1fc50ea61db83a91bce0ec463448bf8b923a2a458c5031fb122ae7b1879a91470c8415cc2b90685227e6fe8e8c8f4f0cec3d340478e12011c24b48999f763d6c587488d9f7630c2444cf071e7a1a42441c6150b6e185a12ec0ed01d600ac0ac825c90ff16b443cc211007a082a433c065007a159c3aa469b823a016434d486580e6080a1f5c11d07d5218632b827f059910062d1913080f30284200807890bb19d4210867a8ab315642ab8686893313b40a3849890a31ca420d484da4aa35a2415c5091055210e55a881510822a641698a8f0c8e07347a648419a4619742fa85f91a7a19d202bcf8b0c7e015a41ac33305ea09fc62d482f8b66431a0cdc05d0335202e223880a851f13b4147464d89de1932416c03520a50d761d3835c9057055c8be482989ce2142311c1a70c45204e2778faa82b7142c0ad469986761a62406c4e71db9101e179893087cf101c1f347ff8bae40923fdc3c31cf508be184822e85630c941584177864a05da3fac33311a50a4e1828292833707d40cd47e78666328204ec13901390b862ab918c850f0b8414347e386163fc23efc27f0c491f6e198826a8f57069c0d182ca8a6b09f40a48cbe848f0c64123432b818e4302123c5e120f107be17f8023825e085200ec2ff0429005600a831901f606940d085e10fea091a00ac0fb002a008c06581ef0f5603bc00e802d10f20b4c29a8898803b07bc7b180fb0f560074011884306560c5c41588d7029e0b4c41641ef83de03bc45f8f63105d1eae0f787aa8f8713ec70041efa43a07ba3d5c0ef0e65102e1828fba83df1fbc0f781690f561f0c20581a303421f2664081ed19111f0e0d08805102a203405a8c81051a31da3d5c1a7034239b20f7c7ef020603bc07d81a10f56102c0cb8c77190207bc3e18317051a20323e1c32b104d1eae3d587ef0346058c3e1880f100a205405a911e8f87102c0f747ab820603bc07d81a3034e3ff23d3c5050d2d1e96303826681df3c8c07747a189ee0c341a18215201a17cc38c92370252189c2638e190f12205c24b88131d2a0d9c86288148f3b016487545b585fe0c8c29fd237068514d60d181a71f99009e0d1802701de126c0d08535003a069c29f865b04d619e417585ab054a0ffc0b184be8a7f1fbc41382d71145102e05880b31069009e29f85050f3a063c0778027003a3ccc0b0840b05fe1e842da816a8f4306840b491d305551e7607789170a7e068c3ce831506561fec3d086cf1bfa3f04446889e8f430bfc0d281a102e202a411f479d8a7e21043ce88f71dda193c42e479d8a7e210428284e9031e14643fd81930876421c3e1453f85fe068c0d3892d1236064c3e4853f031e22c43ff84ff10ce23ec7dd86cf1bfa3fb40bd91a510c114fe29a853f0cda228c16b8f4f104d1e562828fd88c9f14147a4453b89e24562205c323063e1f7a074c1a3034a0ce4074432b867a389215cc71d0e620d42153c717218d040e081840b05d6069c0d082a7054a058c32086270656068c15b866f22ca1d5c9308824856f0ae415b432b8816040c19582eb034e0684296880f054a05a48f1452d834606848028d6c88171fbc081832d0a5a102c414853b1009102e29687ef02060cb4198888310c2102c413453b8396068c6c4452d8fde040c19581a1105a21948dd880e8817068c0d081cb03563572147c4532051040e0d281a702060c4c17b4103851e040c29685ad0b56102a296c1a303423d72205c015003a241a081c28f0206102c64b81a1045a35b2205c01500460454065428f820638948f181a303420a3c8658804851f0c3c07791e3002a008c147840b03de0644065440b83460684116852c83df068c0d08c89188e07bc640428f903e06443cd8f5b0d9e37f40c687cf09f6481c7b8880882073894081828e81d303a4131428f861e0a3c205853b0322059c3d082d50f4d14ee187828f081606840d181910f3a06ac296cc4b03e63572205c1910f490a3e3f781910f35040e71280fb0a6a005400e8dc30a76040c305840b08a60ffc1479165012d0a3e0d181a1041a07dc1cd88128207370c00a802301f6032c18781a3034214b48f18103190232240f6880d104a0a3c7e34103a3c6068c0d08f8d11ba040c62581ed189914b629d87ef01f6005400e80970046032c187852d0a7e05a489b864f03990cbe19783131c490b261bc849281df063c077819502521f6c0c987e705921f0c3d587e30f290b260778163031e065409487db0fce0b2442687e701de04a40ca818f02c61f6c16487e30ffe34c416987de8fc70c8c8b392310e310b260d181a7118a1f8c77a86cf1bfa409c886831d05922222077c1950fb6064c3f380ef118a1f0c0c7884d8ff60c8c826916681df1f6c0c9887f031e232c3f187ab002a068401185051e923f6442680ef019a22ac06b80b318de0a34636487f8fb6064c43f87c91a620b4c3d3487f8fb623a4191887e91d323a40c787fe91d334c4169818f0fbd21fe0c980150046219c06690b31eb63ef441a88e90342090a433c4e91fb2115c270850511d210740548e950d9e37f47db47db83261f9c3d2887f032a063c43390a70fb523a62e18e8a916f116c82347a18346069c474424d849a1e82458c3230ffd22462d8867690df114428c47e7831e) (ReplayFast.packedGroup 6 0x13fc1a7834b0ca21974245889a91e7105c21c892321923f4c44d86530cb20af47e582d310f523c620b843900ae248a41ec65b0a12105c34a82eb06620cec460885911e2105c21c89230d1613c44798689082e10e449185c30762230c41e48f1882e196c284869506622304353889b0872248c169864110f523862fa8f7a9043179c347473b82a23e9221cc4170e760cf428686950d2e19442f784390cb6244a39dc4170ff2105c39d88e111811d0e19d8141082e09ac4898143113619744788f4b10f60b64410473b882e0d3c1a687db12261cec3fc84ff0e1e1b747e086a311363c9c42c473b882e1f6c48980d31fa617bc3288439869e0d2c1a684fd0e761d0c7228141214210e23a1c34f06960d343a14a998116469c042802a9263390c21c448b82863f0424584a8923f16ac33c87cf0d3d24361b382e4914f0d9c22a922f083121be48e84c3121d1ee63df84c30f711fc63fb84c30fe1213e45c84c311651f5e48c87db118d1eb632d8509082e248c1a5834d1e92200c7e9885f122217bc3fe84f901c610e4721817c8d33196c28486991fa61f5a22ec5f91005114619e86ac882f105c0ca845d082e06540c987ad119a1144453844510de193c42749079c8610ba437c32910dd233e1a7834b069a036428088ce8fe70d241a687f28ed71dac77a43f587ea187a47fc18d100123de09d802b06e6124a20bc193082d1fb630987b18c620faa225c0450e3d105e47b8451089613a422b87951fb2138427a85070f62177c8a885e5082e146a3d8c7cb08a21fb419188ff0f62237c18088e891ff0c8c47f8445121923fe191830111d2247a3f6c45106961fa43fb84451bba3b9c75b892c8897112c3da8451089623440c787ed088a247a47bc18f0a06112c2288fd911a21ed43f688fd06463d24429844510dd105e86884168f63247c3f4444b831e112a3d1c3791019112e48385051e9211440c9844a8f2f0e3477388f688971ec422589110f2e1e8c21e886e8f6323fc3d8475989ce146426f863f21fa48ac3ac8494925b37a42528d56921b24343fe491f8646243248dc58b0559245e1bb8375001e32da486c0d91219241e22888e30896241a488c32106461f5a225c44b122123de2fc820490df038c486479f86762012228c19308b61e7c228818f0ffa215c400479f90de23dc3cf891711fe23f248bc79f08a2063c3f690ab0c9e386482f87d691ff110448848f789d21fac228818f1001232613b88f484eb0d9c13a86271e7e48bc2e1925b0d5521be228818f0f2d1e9e39783fa8f3f0654228845d831e1f92228c45b10de114442b88f688a321bc1a5834d11fe215c21d845108ba245c06c87b50a0223243d1833b0f4e20142f78319085e1e7c8f08734922f0c8c486491186920d3476c90aa921b0d2c1a685011cb605f247fc32311fe241e0c987ca91ff1404483886f01b2409c36e86e11c32391447f88fd1fb242b42ef851b09c20c5c84880a9110a3b54487490786960d3421d845d0a021f2c06c8e5b204d23fe1a5834d088210c247dc34f069a135c372817a919705ec19188cc90df232c470834f069a064c0ca87ad119a141428087130d9e3ef445684e910dd23de0ca88cc9197140446548e9869e0d3426b86e50db205f407f817091c30d3c1a6850109ae1ad46b848dd8252235e048816a91a70f8c09d48cf9d7a1cea465c193032a1f1446382ff202d232628080e306960d3421d84310e721b9435148c58a163bca42dc3170c82216a455c58b0f9906d60da85a704250b8e06d8321088e13e42f9835105c63cbc3ae4887820a0622423c43f1389210601689d6904f30e46218e29175d2096723840a9047086c1f590731ca1207e1a6834f0e1d1e2e1998f4684eb13b413a8e8302521e3c7f7878a85cb16ac22983d8845747dc819420785ca08ac103481d864217ca40bc5e10c2507ce62c81f31b110e961d28b9284bb157c2dc81a0802b005412e4057802a015a40ac0151081013e00a804e9023005470e480f802a3632404c0151b89201600a8d868feb00546e641f1802a07c2014c0150051005e00a80168c430054310403b802a00ea3f7c0151a791f9e00a919282b300540ac4579802a15e23e7c0151a251e8600a8cba8f3700543f345ff802a17fa325c0151939041600a81048c77005448f4639802a2442162c0150589151e00a88fe8a830054470452d802a1fd21f5c015119d0ede00a88c8865f0054443413b802a04ea15ec0150c95091e00a8846842b005441141a7802a18e205ec0150179069600a863a834700542a34121802a04820d0c0150a8100ae00a802a8207170c75440ef827a03a614784e32225005629680148067120c01983ea804f140c72940158fde040c40880ef002a2094013881f034203a44048321042906860818811002a03bc41281a3034e0684465831f1f9a203a0d0c10310220054013881f1156201200ac0ef002a062c3cd41038342040c18881a50482170c077832f104a496c46240ef8f4203bc4088247020503be41387a105fe1f3c19181a306861c5c6fe80ef076e207c6c4880f1bda0af47e08dc70cb620721dbc337076d1e863e788d310220c8c4128027103e085646588051f062054180900d06861e8410a8627246e2074094907f102d234e41281a50342040c4628311015209042e18e0891970c040d0834322fe))) (q (q (ReplayFast.packedGroup 6 0x47c145879c837f25a428089d3037e263c71489c91f0627044ea834b12fa3ee47a484df069a0d24193865d13390d3636787871dea485409486271ce50d2e19486a30dba37f48ad918e869337f4351897d02fa035462741bf93aa05d40df897d0c9e008a0dfc1750496038c07a8cd4808f06fc765804685bf0c4c86d40238a7a065a00bc18f1285002623881a0800b10e41a7834d001213e40028017125e1c4c3ae87af0c5e23f200bc0050012454487e834911f9001621c800909f2243c00b8005125d005e1a7834d09161c4c3c3926a800b002400288cd121e0bfc41e885b07f6008c442400985be0b6c00b80050872105c1a58009109d0d2e42f84388013002400b843905a60d2c26188730c4a24221a5c0091232189443b400989ae194420b80170012001421c830d069613dc45c883f112d0d2e186800508720d3c1a5834d09161c4c3878129109e1b3c3c387411d060e544808893098e12a416b88d50282454c40c44d79fa60b7a20bd0c905bd005e20b84d7002e001446382ff00120b7c2868f33107e228200bc2df000a432400b86c7111e22b4169887089af10e427c834f069a1c4c16f84390d9e1d7434a8513089a135a20bc439069e0d34186851d0d32148420b84f70e261c46367875d0f0e3a548628512882f105c16f818b0f7d1a6621c84f90c5f0c3421c834f069a1c4c24586cf0eba1e1c0948e950a263a0c34180a90876189c2e18f108a430b7c21c834f069a23b427b87130916131c3c3812911a23a0c313849706da18ea28ec73b05bd135e0c587c485bf0b7c21c84d70fee131c3f487f1000a1f9428e87e105a60b5c3ee87d10c8e41b228ec2df0872135c3f888151001135e00482df100200143f282ff0f761a62005c1b11ea9002621c834f069a1ad427c84d6800b001416f818d0ffa1eb421c87db233e1fc2002c7ad0fb6001416f888a800b10e4290800b000a0d3c28e834d09ee130c24587110f1e3a0c14881310c5e00243bf47ad85be23fa20bc439089a1fca1f8c08f02350b7e3e5843909f60d3c1a682df07e20c3426b8711103e1b9436c878f0ebe05c474186830a2602a486283950b8610ec47382191e921a8c42a43f185be1f2c20b84391212130c48c87ad0fad0b7e3e58417087213ec1a7834d09ae1c44372878f07e20b7c3138e830f6a3f0440a88a08f6b0d341a7843909f61c443c783f105be189c74184d70dca1f2c20b89190f6a37b40a08fa48f6b105c1a6834f087213ec388878f07e20b7c3138e830fae1f2a1f8c43909f60d341a784d70db2105c094848b155604f444042df887213ec1a6834f09ae1b943e58417092e0fc416f82ff060a0c3447d88c71102050448188a11f82246423585091b0a05ac45584ba87e3125c1a6834f087213ec388878f082e0fc42e18f9f0f6a23e41b38e7311be11ac26389188f6b10e427d881f0ebe1eba1f8c43909f60d341a784d70db205c405491ff103e1d7c289843b0e221e3c20b84af07e23e7c3d788f887e310e427d834d069e135c36c81710152207c3af851307e221a4456889b0652214c71d88371eb61ed244dc43909f6207c3af851311d21ed60c887b490d30d341a7843909f6135c35a91e88f97105c21c84fb069e0d34497830d0916135c388881f02521b643c7875f02e23a0c34185130152431431383950b8610ec47e8f11121d1cae0a088dc882f10e427d834d069e135c35a872b082e21b443444178322105a3dcc3190bd60dd483785650d11105e3958175082e065c3ed889b0f951cae459843909f60d3c1a684d70d6a47a421c84fb103e1d7c28988b3114a20f433e884f03221ee447483270e5522ce21c88a509f60bfc40f884f0ebe064428984470f71229621c84fb069e0d348cf84d7103e1b9436c875f0a261a54466891d11960bfc1918def098e0504474812911c6235c3e546958c7e13bc7d490fd05d60be40b78129092e12542b084df0d2a1a5c2db82c4913710e422388ce911706343fb487b8cea19e430986310b3a0af23d3c6270b8d0d261a4834d0b8617843d3486f89de06943434869869a0d3c38986cf10de1b1c409886902522aaa437c8b3225e216c43447df8ce6168c3ef81a090c71fbc33985a322760682395c4390e56222c45087db233e217e44b84c311251cae1a5834d0cba3ccc8648d2309ea17bc395884b1f72217c35180e31261212e32e8f3309be211469b8d230bf217d415e914b0341211613f8f908e571f948d087fc87f70c7c190832307f60c7c19083230e561f847ea884a8e57432432e8fb912210fee21c8349069e0d344008863114a21bc48e883d09ee13bc87e91510e2621d42e188fd0e560fec422486f851203b48b08c350b56165242dcea31f96190415e865f0ce9189685a8fcb062e190426d84d90bb2173470a82c505e2189434885f9057921661628694907b21bc21c47a7908a02e43d38fe28ff312147fa86470ad219d40e6867b058a3d342d685f50ffe1c223d3c7a70da91dae8a785d90b9a1d0e32f865503410566110815887f702e41fd448b869e0d343b54439882e24a420b84391246122c45a88c08917105c47987f9064620f448984ff11e2241421c89230916226c42d887b225e1b3c6fe817b0d461d0c42c448b8916105c21c8923107a244c47987f911e224148e2887b188f190433a448b882e20f448988f30ff2) (ReplayFast.packedGroup 6 0x17d4307434f8b5a19e4159867b0eb6458c86742b98572065406b8c4101ae0d3c15c848b0f2a30a21a7c18f0573035c15c8017187a3d8c58d42b9857206541a7448b81ae29b45fd82ff0c9e2dcc19090b7002d0d3e06b8bfb01ae005c1a78e0d14d90d3e0c782b981ae0ae4245834f188112a6182817089170ae40c6848a8573035c61e801717f60ae4254923914d912a622384a88573035c15c8bfa8a4313ec17f8ee88573035c17f8c3d16e60c8415c801689530bfc62084f90be60c7c2548bd2823f38643af835081af035c0ca811e89af170c0a3411f81ae047c3278bfd09ae0c040c7879f1d160d0c2e187191c323a540548fd908ae086226bc017031e1e7c85c8c2a823f035c00b811f09ae148431787171bfa063c3d644d7802e0c040c787410f2a135c85d877e89af1e745b0449986b60fda08fcbfd01ae1e5400b8b4b0f7e2fa206bc11f0682035a08fc01701ae135c08f90a714d5047e26b80d7023e30fc24c831f09522f4224cc499002d135e0cb84d7023e005c3f887f710033d8c58e47f786a21d7c70c87891c4e3bd482d831505222eaa3f8cfd5023d169e2d38a991f0112a60a78f170cba3d2a08fc0d7023e2dc425487ab14d512a608f801701ae2dc461f8321093300b45d38301201a0d0c85c8e291d16189c38c8c271866170c70c863b1d2a3bd41b880a90931047e06b80170602047c3a082b8823f005c08f8321063e2dd48648b3c823f0c0415c40d7802e035c26b84a90fe22c647ad80b10daa1b0400b818d14d603640848c3f023e110461347f189520d3c61f44a9802e12a4223818d0fe2436c17c80171b7a144c3af87890d02189c0e687f71ec22c723fec017019e1f4464b47f7823e118a254c017088e0c440c687f10952144a3f8c4f51e92482a3f2cf6315e9135e06b84d7002e2fe40cb8fd51ece111c1a8875f0fca3d8457a47e58f12386419c85e3084645fc7138b891dea3a0c11c82ed1c5204a43138bf1222e3bbc739837106e6041423683eb1cad135e26b80d68fab144c720861e89af2fe400b8be909ae291427d8761889a1f5428944d79faa2ff206bc4d701ae1d82245c01701ea1f5c66a41779c32407a06bc017091600b45b88ba7060e063453580d70fca2c6410b8f5b0d9e37f40bb920717a213d47998c3e8fcb0c448728c3e8fc740c436e448b802e06343f1848b0fca2b348278f610c4e113c0e68b568fcb1fc422787e4891713ec24547f1861a1fc474686dd1c321e247ad868116021fce31381cc8fe3294450187e9a1e607323f2c5131ec21d7444f8a028fc70c442f1841721ca0d1490582f3048a02a474a86cf1c3237f43af8513089e29447468b5c8ec3005c5a58bf90ec21b6c52247618ec2005a3f0c44f1ec11d865fc8b4b01b6111c1a88bfd0ec218ec06986c10b4617bc864810b04a62ee483d80770396084455047dd8a2636543b081ff21bd1b6e36d8e8c8faf03647cc47c5998e07d466f44d789ae1f1234cc7d506a1135e00b818d0fae1f745b88c271632135c85186988fbb1f4424580d9088e1a523ebc01706220d1487282f1187e1f5c5b08a5b1d1a1b74778912d17311f5e2268a6f16ea02cc06b86948fab1d7c70c8fbc8fa302cc0588b0a8f8b1f145f447cb89f61f5474647c5802e2fe45a5844d0166036c34a47bf81b611043dec0b30d291ed62d686728f5b409c537479f864629ba34dc6391fa50016002869a801b0014006412d800a04b2291c0050a451a9600286a48f3b42dc50b477f8f56296a3a0c3230642285a38ac3111d111a6610b87e288470ce42f1831504363fa465a903f01920fac2118f788d2b37d474a4651879e162c816462f8c922dd22f8cb7509f22072290c32116e91476896875e881316b420444d79eb63ef4585425386a2036c3ae86fd04a512a6713875e8917285c4058a0285630c2c15844178bc61a7a158c21705610fee38a8fe48763170c1d842058cb20812159c5ad0be219e208fc3310bfa3ee469183450cb2194c177821520e6415200bc11f1286063c00b84f913a1005e15989d1023e005a1a4c3eb04d10ace1a489d3056617ac4e0843f0692274c159887509de27242f085130ebe38648978fcb131d0d2608f894313aa0fec1a489ab0916105c21f89c0882f0d244d5848b0876047c4a189d51fa6034c2fa8443136e105c82f448b86420c342f944179c321e2474a8f9f0152170c20d836905890ace08f894312d20d244d589d50566270477683fb9faa25f2159c11f128627541a489ab12d20fec4e982b3062e263c0698fd30b0a3f542ef85f512fa21bc19081ef13910fee08f894313aa034c7c189c1061217f44be834913560c84324900d1d1617cc91b86270b8610ec22189c91e7e26da1a4c11f031a250a08fc3fb13560bfc191811f06920c644ea84170f3e25f421cd0b10685105e3a983fb823e31744ea434993a60d244e8830d13aa193c4be8329032a26ac84789d50c9e1a8c4be434993a60d244be89d5023e14440ba8197069f0cec3624349823e275462e8348869b187c1a5ce410f5d0d263d589aa823f047c4d5896913aa05d4145897d0c9e065a145c3231bfe1a8a08fc11f12d227540d189d109f6068c4e8921d1382081e7f181bf9c8e1eba08fc96913a606fc4d58501000a0c8c18487bd218e4034745801d0e2e1c641038dfd1c321a840be817b1d2a)) (q (ReplayFast.packedGroup 6 0x44bc169899b0bd6226c144447d87b600640bc81af09f21ebc16985ab0bd645844cc43db82f20b6c46341af896a05e416d899482f300641ed8179035e11f41a8875d0ebe37f470c840b155604a488a8a41221a2fbc4158bb488fb00640d7817907b6111c27c83510eba1d7c26a8e19155604a488a845111a506be0bc83db035e13e422383510eba1d7c6fe84d51c3244bc44080d9221a2fdc1af8bb70a12050423e41af87b613e422383510eba1d7c26a8e1908a21ee20bcc3db088e13e4289875f1c3200640bc81af10322e320d7c15d1f7a2e120bcc3db088e13e4289875f1c321d7426a8dfd035e288406c910d02f22df40a087b90a1211f20d7c3db088e13e4289875d09aa11445c7416d89f202cc1ee816d1ed206ba23ec66b0a6241121edc4470a220f6c0cb415d82ba412488a43db87b6006423e856f09f20d443ae875f09aa386414490ab225e0b4c2f58bc48adf0c640a885d488fb13e41a8875d0ebe135470c90ab1bde0b4c094847d08d644547ba8451179111f61a8875f1c320b4c89787890eba135427c8451179e15d433187a720b50a2633183350512057c7ba8e6501aa08dc44b847106fe0e1c7cb8821086e1fc40d082f50bde17021edc511032e0d443af8e1921560f6c16d85eb173d0f6e1a8875f1c3237bc09490ab0eba135427c801902a211441ed846b22262e7a1edc3510ebe38643b386b509f215d470c91f9015237bc85587890c92416c8cd85c3173e2e9459a847d0e1e0f6c2d584531c9210741b4909f112e17dc3a1445188a203540a8865b202a14c625f85ef06fe10da00cc511003214c44d28987088613e4289875f1c3244bc4d48aab02521e24182856f135e0a4c3408e7f0c4e13b424b84630d3a35a2298c0190a6222941698443115a265a466c46b1ee9229622189888a6314443a980190a62144427c85130ebe065c1698e19225e22942358f750e771cec4d148a5933605444528e648a6324e40a8853113292206521912f144115be23584ef063218fc409856f1c423b0a066c46b0a12196c7d280cd1ca900662888019032d21de25e80cd8972055473c40c98bce455a00cc0c908d6142c0a888df1a76231432f8ecd07fe006400788770a22118c0668c4890ef13b444085e78cbe179a3dccbf7225e2e3a2bacbb1225e30ea064c5110f72118c2f582db0f72144423188cb05b61edc0a885e30a162334239857501820324015888710ee126c0eb9138919b05442858d3b0976197c76688c187fe006c0b5487789922f3c1698ba48aeb15d412147b985b6142c43b88010f7217ac43a88c309b6054469d84bb0cde3b341d488c090ef21dc16d88ca90ef0b6c28581510f6e233435688df08e6239c443887711b923a689c85ad22c1233616d87b709920ce446648e785b61edc26488cc91c72cdc1698b2891bf05442858d3b123612ea46ed241007e48fa46ac181097d234e5f7840b171d234622687ca919f44b436e48cb97ee232c5c748cd974a2dbc61d8321003a0a4480648cb9c52300a463c9cf132a38a44ed4821863218f441048c197ca2d7485d8c0a8a63196c29848b985f62072459c6a312e920de4598837129d22ce16c82d713091da60d891028a6f13ec8e745318ed212fa141c531050634fa298c5310a6e34fa3b4d0151d561da2140c2811e7516f62de9184915b30d4452c6b10935228649e84c91281227e4d78987134e0c1c1a58680913710fc4df489789b632e22f4c5c10341175e2f485d70341224e06d8b50911f06f46a5488b814e08dc1f28742910f0ce4443488588e212f2141c2831e3d17568ab85d50add22067b987fe8bcf11ac3f7874306e248922eac5e70baa1d0a43bc6b11d5638aa439c50b01d604142398ec890e3055c695483f82aa20fa434c5e11c45217e5f68be71e322e1242ac21b047d214e23584ed1e19213e2fe8052907f052c015483d8e920bda41bc2d312a120ce15c88c3008a17842f585110626248438a863121ca0d141798e510b5a36ec30b86d71c62118a411c3270fef0c1485b47d7831a01123cfc6391f7111ee16285f91065011615c847b008a1e7a3e8c1d122f1146e1f58612808b177c22b85e522a2146c6bb80450d3e0dea3cfc7f70fa2005c15c847b1e162ff43cf88228fa3005c15c847b1e161f44067864f0fee1f5c75a4823985629bc58e80b5088242fa40fc5ef0575206618c8fa88fef063c23dc47b17f20ae400b802d174e1fdc40c8a6b0646409c36e8e1922a244bc6194819987e14ec7e980d30c3617e42fa85e503411fde23d8bf9002e309c22080b321561b3c36a8dfd0d8237cc5b88c3f1faa1fda400c3190bc2230c81d863110451ff62fe8f7b1e9213647dc86590ca617c415e914a8407080c13347e5a0760b1223dc47b032d1486846828f01d24814469447b8a4211ec00b88011faa034c2f78f6305c62b32290c2b90bd614823a0c7ff0341148623d85210ff917c6162921a8a43005c15c84470bc20c64490903b11860bfc31888230a4218ec2f845218e82113452d852116c111ee15c801708f62fa42f587e48fef42a4535447b802e0ae41a8875d0ebe386439684f90166102c0b68fe5035e0f745c485c30e26446423d8bf08e831d0440390b914b51fc62f385d503411eb67ef85fd067616b480986930ca615023cec58d0cd91dfe0e98085230d18be2d691688917) (ReplayFast.packedGroup 6 0x3f8c4b0497da1fa453c2ec85cd065d0b2e33c82cd059616b42ce909886ab271c7b18b10863f0c7c2f9415f82be0d52207c5ef081d25a62d18406928711c47c84931817224d248cc5fb12311f563ea8a3a925f0394073802a8127074404990f892533a742584711861a1c423bbc30d243e3a5409480a905521ddc1224449889211344b149238cc620ea48eca750c3e28220dfc4f9037d246e2ee903491f30b3416782f504fa09fc0ec81d70a8223e225cc3130c823f2c4908e5d05e24412120c241097124662cf8614922702cc7c748d5816602e44b748c589f21eba3d0c4470f41229e46288d4853b13b44534297853a0a5a23dc52f08f51f4619987d090cf080443340e186460382434c31910d1200649088009067006441948458cae2112416c21b1d7d1fd619987f48aa31544416426f85fa09ba488c30d1cfd1c0e17e8702921f0c3491b490986420c8c509490586420c8c50e49038642260a1c1c4470705094621f844317b5093e128842b049d24067f18afa91ff0c8445f462b865218aa3a5cb670e962b4a47ec321218d1dae3b590fc91f7117c45d48f9817a09123d0c43f134d0f967518645034108961f2822482f30c1469c404399e60f5200cc0190622436c00c817900861f6c3d08311068a0bc4354871511e11e860218019031a1f6c1888345063a16b433c87a121de10ec4a488d50a6d23c64ca89a305aa256a46ac98301c625223e2c6170c26167489e87c50c0506ee3af81778f1205da0bcc1bb124205e20ddc01902f20c441a282f10086063447889db213623520bcc0190a2223e446185e10bd60c44744903b068a18c4179917b21de06ec0bc846291f323c402188c691ab23544c148f384fe0682478c7db003123b689c909c83fb07f46b648e7807e0df246ac6a3129105de77c8176907b46b441e417982f24402469c4ed06e2124a0f1c1e31e0e160c307489b81b2335241fc29109062dfa0bcc58911de05e44ee47c5843e420207ecc5301fa323237ac4b702d501360b18167009a20fa365c3270a6d1abe26c8dac8ccf360c74783d6881f1424822440d8b3608421a7c6670341090665684ba80f31d240f8406f8a121abc726806e8087006418890db00320c442888e89008617ac1a282f31242178446182451ca23d642d690ef0cf2118c65e910080870064288804300f2168c2d685ab06220d14179860b0c12118c76d82450b8a3a8c89f407980320c440c68e89008616b484e834505e60bc43ed82410f4219bc76d8245227e0aa40b480788483010c2d586cb00320c440c68e89008616b484e87db00f3111c8f9824080870064188834505e60bc40c68e890fb619e43d0865f048a03d403c84171eb227741a786a92202010a1a7c6790f42185c21d834f048223143e2407980321444188818d0cf219ec3d08edb0ace03d430b860f068a0bcc122807908760c7474487db08c6103420784b1113611ac24981690de9231606c80db14391bd61cd86f50a6e295a44dc6790f42185c21d834f213a09043e286f501b613245b746f581b62d72120c6f51515010e44d860f048a090430180431157149c0e2489fa282091244dc5d10f42224e3f7867090e719ec410c3cf0fe20f5a335c6790cd619ea409c81308fe12040b48d18902737440b484831a151fc601f92088fbb35a40fd81ed1b291ea674b84b880d701ac03182108e7748d436e46cb82ce1b2c25f42c98c860b2237ac7cb13e51a665418a891e322a0220fc75b083d19ae2b387428c9345d42eb45d5a1ee44ba234c5ab115906ee2d6860f0f4219e20aec5ad231104ae22e88e1034102b62648c1c803314440cb80190256006428880ad1d463fa41f581970672108c46481bb196218a40a886ad1c561e847be86d111a902b605685110cd614440cb8019015a14440ae8649119211a41598f3d154a47ec2d584530ba9192605685110c9219ae0ae89b08c93006449080ad0a220574601869917dd18ae07185368c53142c0a888868bab111c5a88893177a13e40e587dc8407036406d8a0e8377086c18a8cb504823b7c3078f590376080a2e2c5e30ffe183c2b7c59d034114c630a86130b3a1502291c43f136511f610f81a088d334ec2388151097e225c2f186750cf219142d5859d0b2a068400787ff06f618246f54451843e3fe21edc997089226621c1c43f138d091e2c5857f07ad02b6288819702a20064658850b015a086c19c88870d5a04e482e91da815b144400c819711920acc0ae80ad035f268c16b895a82f33d64122415d85b6065a056c511032e02b400c812b88d604f424281511a762314455816a815b1444056819681c30c7c51e40ad80320c5428883510ebe38648fc80a9015a086c19c903f08463fa4711886910aa174462d84f3037621ca056c3510ece1ad417f8019119202b41a8875d09aa13e42238450815b48641a14019803205e40d78987060a0f6c4d4815d0eba1d7c70c8789155605c40949115134e02b44d383dd130e04ac09484d5135213e43d4849d102626bc44f8f9f0c5218ac38985c50dea11a4291812d070626c414482db01c224ea0aec4f90f5e269c0ae8247135d0f6e27c8e29225e26bc70c875f0f5e17ac4d341af8a2206bc0cb428989f20f7421f8430835f06bc144846b02f23dd4169873a851314440cb8019035e05e427c83db08fa1d743af84d51c32))))) (q (q (q (q (ReplayFast.packedGroup 6 0x114c79842538396094a0ddc18b037526be2cd86108377063407789af1242300c18a89b103760d424d7c9b110162bea4c2c44d1ec1253e229827481df062c07748c9818e178c8ec832a826f26bc5b241259aea04dc0928e72903b110c60b461988aa09d217ec2fd206d0e567ad8b1681df03bc1ca861912421a444ca4619872a03bc30c89210e971a4459a46199066248440c85eb2176130c5cb453989ee3d821cac39501de14e41a0899505b6015c02284c3131914e61a0862510b61b1c6338044872b03bc625839501de0d0459a82db00ae01142618b2c872b0d0442d80450c8215f43129043039a472c90c84f724010c7e7b18ad0837b0bfc40e41af96463d6c4ed40ef835e03bc5998971166a0b6c86482b9164a111c29c40ef81de31844c140ef81de06f44198c6105c748645bd830109ee42e42f9900d1d162d9c26384c30876189c2e18b5d1e7e2dba0dec315066a09dc46c81bd1e3e0cba077c0ef13060b6c3fc82b9098625ea077cc6105c60c7c15c874b15a63e7426384c30b862d740778b6e863f232490c8df915a50b8e56882fd16f60b6c86482b9168213dc223831e835f0e5441981af05c6265431d90c9130a41ec0ae82d7129d14ae32b913a85c714ac06985ef05c514ae1908bb10c324034745843b089e113431385c309862e945cf8f3f172906be29583951066318463383151fea191c74981b1035d31a613a89bc8a570e54419832109ee14aa452c321088e18621cac3211896471c1ca899312be23fc4c5900d1d16189c2e1899505b60ae427c84c30be6263421d8f3f11490e56625839498cf130c4e7439598c225bc4ed88ff138e276c190900d0c4e471c1a187191c32007427c81290be60e5422189cf200626f2630d0970c75313e22684c31849312e17f88a28f4f1e9c8064c2786a2268a5dcc4590bc643ba428c459018e178c428832a97570ca477e4b998bfa18525bac45f07b12d862038264966f117c1eb48f789da23da580c4591a0d2bb675c8d8293ab05248ae478d8df61e32437c013001e05823dacc6707423182347c04906f11a1e58c84c5162517962af8f530bd9030e061901c8b0b16140d0455989323b3c8fc41a589de1a3a0bfc17f0d2206940c88c00834b05fc2f5834102fe24844008691175e1564617417f82fe410c0bf862510dd0486090858d04cd05fe0c8817f15ee06942ef845921de27520d2c19102fe2bdc0d28b0c82ff05fc2f284f1175d17960c88b8b034a2e6a0bfc17f22a2015c437417f831606440bf87b509e2450c60044f189e2177c3438631215a0bac2f288e1058a43740d047b582fe11640c8884b0f6a2a24600417f832221bc3fe884b15da2fcc5238beb169a2eec194850101c63b5c3678dfd1fc205fc5fc81410cb609ac22e889705e20bac54c868c95db0c0c0c881a5184229745b1812f1dc21a8a437c1911802069461746938bbe2384856886f05d617e4349857f0c192ade0728f6a84fb09f409a8f02954b2adc08d4a998b9a176415e874312851fb627885df08b217943f68686906b0ccc87e8fa90b9a176441a82ef065e1dcc62d419f91c21f140cf49d595ba0b6453d437380520dca41cc46b10712016162867286e7106c20e837307c600aa2acc1a510321a442ac818b14e515665bc85d5187106960d285591532201455285ad13aa190433d4aa593aa19047e58dd50bb20bc417a827b057a0fac7808264900b1ff40ba880495430bc417a827b18b520165d7880510b630fa54cc1a50ab21ff48a1412191c23ee47a484d9024115660d285590afa2ebc540855915130b6455f4a81811e16b47c041a5834a2de40d28eed164127560c58a2a834b212c0d289d50c4a2cc24eac2d3167d069642581a515d20b4c3128adc834b212c0d2482d811e461a0d2c2170c4a0bf44ea81a91059067e470886f034a17640cf82bc905b3d54895443985fe0c8c21c420983a2469c104882c947b020c015420981ce0394104802a913f04cc09c802a8c97192c33a4875a2862eba402ca7317ae2c84386d1c31fc518e68a38c72833f18e46b3419d833a067c386476986b6326224cc3dd087a1262375c31710091a962ce8541113d1a862d183ea8aa717f47dc865920a909ce2738494846b16b43b442318b46177430b4205861a384a0ccc5ef0081037e43a838c81bb17e410240b785a6172410b830106421b7437186f90f121a84381823504623ca413980df01ba02dc2a986a505ae1bac0cc49dd887a3b8a3bbc7770db9275605c90ed1fc5274e05c822e91cb43dc7f1468f86321a3c88c8e5090eb364c43a438b99ca120469984a51b45043e2c3838b0b1e043c13348758b0e1ac4133458187b216041e8400d823a00323f2c5a303411f1629285f9009d1e7e5878f5b13891a464708875118640ec3f284d90d21156647085fd1e921e7c26c85d90ab2183a3dac5ad0c2a185c44185d9065e19cc31888e505cd15f618b86411f9609dc2ec85cd220a0cbc3da42838e2a230c3188801124221d426c83190bc2205c87786170dae45ec3e2857d05e6004c14147779c321e243bb49d1963623f45b946918c621a444e4c5f903411eb62fe87ad1a4641624e0cfc115c526de7f18966935f3f8c568462b887e18aa4d5caed11fa2d0a4ceca0911fa287243fc62720b5056617a82ef055100560e8887f002a3afc0ac8fdc931f) (ReplayFast.packedGroup 6 0x12fa468c3eb07611e6e3fa86450c6a1e6c203821507d63a422d0c46d042907560ea85a1042121b66ab84a31bb9202e26d8f0e83fb37040fe8c588ecb1e7433c455d8aba41a228dc453123208545a0851a8cdb16941f541a7867236dc0d382a88a5308843b243559ffe2eaa0d7c5290a4a19b205bc0b71f81027604e8937035e027417180ef06aa0c3c0c8921d002e0e56872920b072a481c46886dd20022c2a1caca03130a296a1aac191057106be04e81af01de0b8c315819110b6006440d886c835f02740c882e310160274077881b035e00641aa41af8b6a487400c832909f6229c0be86dd1c3206bc28b8395139d23fe1209100815b02b461d480b813a0b8c077880a91d73a440d0480b8322202a42cc0891479202e00c87db1412202c4a44749928e3d8c503473b8b5a19ea1d8c6130c2a05de2ce8214813b0b8c077809d0e761d2442c862b076229b447f817714050ec618b864112421a241d88a0290b303bc171809d0e761d2452d88eb10b230a448e8b0b02ef0c540bb905e923b0bfc27d832111fa0a9c38c890f1bfa38646368dec90b318946154749948a18ac5f4473b813a0b8c07787490e7618ac1f2885b10b2006425b8321117a45c242cc85b07ca2162436ca751f06282242cd1cd0e321e2448e47498e7618ac436473b90b225c442d83e50e9212dc228873b186112de3238f4d027a16ac048845f11ae171c25b83d68e9313ec17f8ee90e9125c61f28a6090b30f945f742419c9a09023a4c7ab138911463d58c22818718ac171409d85c602740618749008a1eac82184590d4631046fe871713a2178c06389711236114410c88588e9716ac04883d70cf201540b547498e921fe45fe4749a0862fec5f8873b8d46145e186873a881b103430a40c38a2e3a8c821809d05c632c442980c307ca1eac1458b228a2f0b8c04e8ea3208632c442983e517ee261c061c3151066178c77580c70186246c3a48459043e05543a587430a2d261e3518c0315f61b74185923492e30bcc1758eeb1065027617180ef013a29148218a6d06423a2c2e1830109f217cc221869f14a10276429809c91f3280426489fc8e972324419409d81de0b8c43690430e9611641f28cb1117a02744ce48bd94d2243c53a409d862a178c77580c71236232404e8749043e1d0c844474b80320f943a5487d8b4619c23b1c76313cd21b61f28a4a8eef37f443e816a8e9725246fd8a08863b1e1c3c78dfd0d6605ec8738ef485c704dc171831d164e317459a431d81de04dc50584fb063a1d2c599877716561c446fe8fc1164a130c596881516691dde09b877705c621265dc88508e9704dc3a582e28eef03bc09b8a0b247225c2242c0c708b221442d6808f105a3f2430e811b0b36198c0ab8f9705da23e218ec137063a2ccc17f80ef14160c8c27d8849117a37b40be84850e32243c70c800c890b04dc077886d14150c7609b82e3106620642f08b2d11f6132459442e3826e0b8c5938ac31ec606444b842e3826e2b0c0778a0b05c62ccc91c8f8312e22cac22c831d165e130c5968275098e2ca218ec0ef026e282c5618323054e37f46f68141063a2cb47d28b34863b03bc09b8a0b15860c8c1718cb716650b8e09b8ac3026e03bc505832305c6470459542e3826e13c459a413781de04dc18782e3090a064449087151cba006441982f105e60c749058b7b143a2d0c7e081430eed24de0c888328b6b0c3c4c386a8890b2b4c2da848509f606444c18f61209e113c31381cd16b912160c889f509f224dc7b0904f089e189c2424973888e3d822dacb7b0c82467c64c453f898613245ab4485839a2842171c81b026f03bc09b8485062a16d45a889050a7e0b8c5a182770d522dba171c0ef026e12142da8b51120a2a0c171800b05ae2a2a171c53f062a19f454282e304ee1aa45b242e390660b8c4b94a8590660abc1718982950716d40778a1c8b6b03bc2428b5b193a16d43fc83e5001632ec5428b3b05ae2a0a542ca8509862cf2542c4c305ae2a122dac7f916ca130c4194517846e225c25f841d070e175a242c0ef0a2e3fd4242870908122da425a4517997a04dc077851716a216d45b7453f860214fa65ec0ef026e145c50e4cb99fea1214384840916d320b40478cad1efd145e3fc8b5b193a0f9465d8cb916d22cec7e081430dba145c3c482d70876466c54185c321dd32ee13b865d066e0b2a65cc4c306462b3465bc90f218d327664e87f9169132761f284c3169531be261804496b72d6c1f284c3142d2d6e3fc8a14826f04dc4908b7b0ff231ba09bca8d01de327409e8ff5090a191c384808f1efe05043638a1b169e37b436e8e19026e400c4298b5b098e2dca650c5ab166d0f9622e8fc5100617d41f24c9d993a31bc5bd4c9d8c82189464cc1cd16de13245ae4c6f96da13249018b5b0cb620ea636c00d02f931862218512801b0164006816e98970364223874e96cb48e44bd4a8d81de12d22d9c5b318e5261e178834484a724842be41bb8286145a077c1bb01de094c0c68b2684a706346308b508377062c0dd80ef130e06340dd8b65189603bc86480d30c7641ec5be85ef02ba094c5464c4b837603bc0c68b8e96cb06ec0778b65130f06344c34b65837603bc0c6880b15a921e63ab86e91b05082e1058879236d06ee63081ba8b4b169483b44d79d2a3e7c05484d69683)) (q (ReplayFast.packedGroup 6 0x131c14d8eed1809049632082850046027426384c30d8e073457f409b893a06e203ac6410cf616b425c403d91523fb2011c075182a191c01e85110046026c1ed808f062e05640ea8161024a3d342d88e53166d008e20c802282b304f4323815901ce074c77f826305e21aa220cc853096d0f6e0478f7e86d71e1c3c78dfd0d660daa153c32309f60a9c1a48e6086d705ec1a4cdfd02fa0674006431784ee07448d38f21235e00ac07282211d7d0a6e2618bf683732c5c2618b1c829b2bcc2618af480eb01d418b864110b615f43128c470d1206bc2e6867b0b5a188c88241218bfa048490d4075807a06e403a814d126a282401e85fd0d6e23e20a6c14d00ea2c5c1b581b900ea0a6c0a68349064613ec28b84c3099249b40be875f01aa144c21d8b1d160e32c40488f050f5e046c1c4802916210dae0dc8075029a25ba1a4c34903222bea1a4c53d12c1053614d8075037214f419d84fb06d60c8c0a68f271f72419484b8659080e060c2a985c3011e0d221b5caf30a2e213c79389c115e90d2618e8f9e829b259c26184c9002e05344b1429f92ce258426187db002d0a6e03a8b2300ea2c5426184c91636053458242998bfa184a0c1c33b0bfa3c9c839855280eb01d40dc803d0532251c5338191098613245248a6d14aa32c40c1884f012216ac22f80e11e0a0e2414d91c114bd0a6603a81b9007a3e0c14c894114b229a422c833b0bfa25c214ccf830986132414c829f14ae0644048845f1e0a0d245228a5b07b628dc16b836b13d90d26048845f0b560f6478281911962060c1c4829b148228cc74f82d7042627a214fc5fd109e1adc52842998986228400b853d029a060c49d80e1196d01d601e8075053230ec01e8075053213ec26184c901360a7c1a48c1c87b71fd43cd866c86d71dfc0ea8e52869302442d58b3716ea3104658818307122f6414d82d71d3e084c560429f8a7a2fec5f18cb10b56024459b83890536081c5f6429989f60a7c1a48323054e37f46f6817d06120a144858298869314f45fb42a18122171c18e8f1a853f3e0c26184c9121e0804639853d17ca14f45fe80910b562cdc29e8cb107122fbc14dc0bf06d600aa100c53d096901d60dc833b0402213c8328fb9212e303c32c8407039a01d413689cd0986005a136c45f0e95080629e833b1f0609b44278f2720ca3ee484b8659058a101c7fc8201183e18e45e24299a37e0032136cf830a7a0cec26184c90492213c8328be90a362f7a124c90f18e508065f484c317cd070e7e082b8837303ec04d41a781c20d0a0c1c66310e10536751865b029a014a04dc53d013505362d485fe828f02cc05889fe8273111c06c853682671b4448c81e681db3e24307409b8a22065c01ec18b1faa04cc0b4803d05563ac433d403d834e00f413b9085031a04cc60a814f197e23d471784f9008a3c8404d82f911b2189c33780ed012e130c3cd88210876144c3af8e190f121a0444c89cc81db02340764133807a09dc0a78f21067221840b581330272227c4438105044213840538075019e19ec2d1852c81db131c07640758542092201ec03d034e051c19c851100ea02540b4814d1e9a06e4155815909e63ac4100867704c609940c385fb0b7a17dc310414d831a069c0a38075007a02540458629010a39ac022851108c6189c322864711ce48fc076c4c3083101d601e873b069200f603a8147007a06340228c150cf616ac1ed81c280eb051c01e818d008a305428886450c6a01d40b387f11d5e03b4231877d247e053433785231259053602286790f3a1d5c8e481c281db16ac27c86790f3a19443ab843b0af2144a03ac1a7028e305401e86450c6a1444279833901da04cc09c816305420a6c0828db703420bdc2ce82210cf2162c03a40ed8c8a18d41f58c150672476c0b5814d030611dc07680c504da1e7471681e68387130c4c740ed86720a7c14c81c31b6e327a01ec18d0672144424e81510d5a18a4076813923b626dc01f803d08c61f3c1edc7a12392111c1ed47cf9ba635a468d85551d6623741d685951bcd148e2238522828f051c39d8c15031a051c5018045098e130c0e68c108af31d7c70c895b1eb629fa0a3c1a7031a189c323814713a2011426384c3083202542d88213036e15e21a4c647034e0d24792857986720a7c73382a30af10d2631a8645067204e41a44147834e191c313818d028e011426189cf06a21d7c3c48e831875106660789b5209e2bfa0a3c33902a21ab43148139136e05ac46f8fa3007e136c271814708321f3c8924629996218a21a4c1b723b603141a449b7811a05aa0d3c317141609dc0a78f21201632fc11081dd113e069a1edc2d707b5263e27b85130ebe38644c789b69417282c320873a941706343208a032086282c1c18c15008a13dc289875f1c32130c4dbc9b7137d282e2239043182a06343208a03008a130c4c7c4f70a261d7c70c898f15760b5c4804a038a1605446588887027244cc15549d18672142c0a886ad1962221c09c808b23b524064808bee931f2f148558bb6930f263c4d3457985ee08842bc816a80eb05a403a889e8a5b0fac13b87f50a5a08544c2c4071d2119b62d584530cee195c2a3866d0c2125c683283b0926f2f644278bd283bf25247ad8a0880eb077c03a40bf844203941f180bf014d1aae22a86aa923b1b4486a89198b1a) (ReplayFast.packedGroup 6 0x14da124c023098e2f742d5809116ea2cdc6798f55153e3a3c0fb409b81362fc44278bf6813711642638bdd0b562e6414d4053803e02b401184c30492026c3678e190ebe014c6fe85238d4623145a340538ebe008c2918e290a7217f4090805317f514e64628bee8a4723145c2424980460924291912f1c521b3c6fe85390d462d3a29ccdfd0d4613c45a8452385c61a8c28b8b8f09e22e32124c2491c521fb45fd884f180509265c4884f171d02b609280231486220470c875f0986291427c85130876132451f80910b563c145ba9161070e0e246798f5513ca079c0fb409b8a5a14e200fc01f0136092405681ef162e2b2c291862b1611148e2788b15069b233c35140ad89f602b458b87d30242088c58a851d0a2610ec2ab40ada25e38a43678e191bfa1d7c6f682d30986050416c80ad0a4509260118adb15c2008c1248ad90186008c2d884c908be2b5a124c02308b216c417186a30a2e13c456f409b849207bc2da834d0afa0a2c5af809b1f06212c5b6457d984a3bb45b7434d85a613ec2be8f270b7a0d345e245bd82423c9c5e645b583de16d41458b6f09f613c45b6851d05a6144c59d8443212a16ac5aa45b588b215f42d8c7d30446155e2fe8b990532155c2f8457d85a62f3c54082d91575148e29188c5156a3f745e440ad815a148e0908f27126d02b63f680ad1582381c5ec42498646008c291824923822e5a124c4c30b620c8c011824923822e7a291c0230a4615f45d245b185160b8a2bec45905fe0c8c27d802305160b8c0908ba306d61a0c2e182988a470a2c01184c306460b8c2918249849204842fe80531751148e01187ed196e2ec20f7c32303dd007e09285230b6216d400f857d118a27fa2bec01f0afa231452c457da25e38a42618e190afa1c6446288fd142516d60928a690b6204948978e190ebe231453045b1824a008c51384c9144602442d5845f16ea2a9447d452388b204941728523003e16c450084f90a26110c52780910b6a285447e8719122a32ba2dac5fd208d16c68978e290986386438c82d30afa16a447e84f1140d16a650b86a7141915f67a481210a1229b2291c52305cb04940118a27098613245148a23012216ac1728cf31eaa2784517884f11da07da2bcc52d15e614e68978ad48a5b3f8c8fe8be7025e2e1200fc75f0a5a386400f41218fa60bbc090452d8ebe1d9c70c86b5225e0b4c16c88fd146a27ac3ec8a148a470494290ca69225e38a470c8a750e321fb44ce42a7804628ba0a9c153066627540154125854e0494285c4010c750d5e27684e507c623da153c18b054e0e0c1ab8f6309f212da153c12503160a9c06487d686af062c4b7850b070613e41ab450b824a062c15380170193054406444b9842a1482064c4ed08d6142c06483e109c910264b7844d16210a9e204818b054e0e0a204c409054e13dc0c584b7804625bc5888ae108ef2094289440989ee10221abcf6106ad10267b082a703160d5e289875f1c323f8c4e342a7854e111c27b85130ebe1e241ab8125031645445918f9f0b8614842638b0686af0a9c2238539054f062c4b7818d031604940118995054e10ec22189bd04ea14842ef89da854f26c427b85130eba1d9c15384d50d6a268c47e82d9029e0cd44c1895b1c0e42140e88fdd137a0bd406a83811c96099218bc513098e10ec634430f91aa271a153c2d31361074e578918f168d05663f7867a829b0244486412582b20494153818b02b20534092c12505b6074c07782fb02b204940c587d709ee0c3c4b38acb06420d5a187cf6309ee25ec1908eed240226fc263843b136a18ec29285a4854f0634579414d9ec605320e9cfd5024905660ac82db0249047e08f912e82b3062c0ac415f9faa03ba0a6c18d13510496092814d1ec62c5a0a6c1250316273a092c18b029a04920acc18d18dd049601181251c321d7c0c68351136105360c5814d01de44bc70c875f025e0d44481801c829b062c0ac8023024a053470c875f06a20d04261804505b2057c4ad41598046049470c875f029a0b4c613414d804626547b18ae0824b44bc4ca8f5b15c1026e1698b3a80eb21bc9088e5901a100f620385c0804700f41428023013a13dc0778137013601d40a68125098e130c0e987f902b1074e5338a43149e0c2c190801d0be604a421d874a83731d7c3b38e190d6a23f48f64159829a00f41428023013a03bc65c84c314d10536142802301de12d403ac1910b6a0a14011809d0986131c03a809b007a03bc4a08a4f0fd2299a04dc09b007a0a14011809d01de130c65c8a0081370a1401180ef0a22065c01e8285004603bc18790e5141100f604d803d02b206e41428023013a130c2638125026e13dc24e8af90ff20ca40e9836b1d06189c0a681cd17b9074e194902f181e23f400e80910e2e04a46fe908283730a140118a8d02b3206c01ec03d013604941428023013a04dc0dc8cb90986056414d41b9850a008c01e8a8c82b30bfc14d8c3b029b23f470d82a6807b026c1428023013a04dc26185b5032200f44e7409b824a0a1401181370652027427b849d01361fe40ac84c70986053457f8b1505fe07341b5887e82b30ca41a0819102720a7a04dc28500460274077851102b2026c60a840916d2065a0acc285004602742da809a824b01d43208285004604dc04e81250d8e189482181cd0986))) (q (q (ReplayFast.packedGroup 6 0x38643c4908b0d060a4c05485c31b010a268978e290d9e2d3c6fe856a849313ec5c38b8d05c6145c2b541a786522d420a6caf115c60f74144882b0e1e129c57a40e985c644bc5a44093824a14440cb82ff003e03543e180e90126092409281a713fe0e240a68a071c52127c500414d90960532124c0e90126092409281a705160b9415388151dda0b4c519428b90960b4c1454249824a03a40498248854f284c7c18a1a849329847768420834f008c4fb8a251dda0b8a049c125034e024c16983891e4e27e2049c125034e024c124428b8a5a28ca049cf270ffa13e416980930faa28ca124c125034e13e4145809388860b4c16c843f149a28cc04989e8834f008c1248e47081d03a60d382a701d2049401189f709e2281c71484251401053616989f881d303a409284f105ca13e440a814d0bfe11dc38e873118c111de16988fd14190b9623b871905a623f42d484c3142903a6171832105fe049401184f90be6110c17280e914450a9e09281a7054e241429084ed01d2454430c41a784e2069a1c4c1251411069e1c4812509f2069c38e87310e3238648fc80a91bde04a4289845900461444290814d0f2633cc7aa82d90ec509f60a4827c834f0b6409282ff034e2a044f944779c3244b48978a6687130494153427188b217f47dc86530761081e27d844d08ed007e0928511003e065a090c4f910623d7c8f7405380463d8c4fb403993f63d8c49d401f80a6081c01c801f071204840e9c02300ae20542d081d31f0618ac56341d3970a2d1c5da83290d4609c40e986dc8b432fb43158b4e8713014c1038039003e04840dcc14d019a06e42da8af48373053440a80cd071206e221cc271220e3f021c4c389168a2ecc19486a304e246421c4c57d098e2d2a0dcc02305c615f45c141af969e15f45f14121803e06bc1034053824a00e44fd80231442081c00f84f9024206e422c8693149209d40294121824a13e44fd8023144217f4090826714923e0c52084590712014e0298443147d06e64fd8a0f148206e446242078072081c0dfc901037e2fba1fdc9fb0a5a29021d5c5c907f6187a127c14d16a215f45f242078072007c57d8459024a0eac011814d171e014c04dc44317c9014e18480230a261d7c70c908b02de02a414680528073007c04d8039040e093c21c862b05c614b4462851d15a20b4c0cf8ac4887310e4171881505a62ce2127c2070072007c127849f824a008c2108eed13ee1096169881513f1108629689f4849f049404d8039040e007c50989ff037223f438c8caf015204944ff8a1311fa1c5c37e8217121213e4289843b049e0fc44f481cb102a28ca123ccf31ea9081e01c8125120a026c00f80230a22081c048845f0b562dd41238cf31eaa109421080c30c56231428e882f15a1108621082d91085109609282a714c2127c462424789de453c87e876b1e0a091c2ec85cd0a1e394c92587e6840f00e404d8207024a16c4212862b0c45109660586290843008c5cf42078072026c00f8125229e1dac4be84f91b56168410384250a2610ec462897d229e185421082d3177d10963b386b505a626aa103c0230c720b8a01cc01f007206be3e98223021f17f47a484df09b217c42d18f770c1d00e60d7801f0136081c22f8091023648440548125004616ac7828b750072043c67980d11ca63d54050842523f21b3c6fe8ded0282235c246848f0962171a212c02309f210948fc8e190ebe0b64289843f13d1081e22f809102364844103440f918a2892103c45f01223c143b58ce10d6d06be04d801f0c4206bc3128207081e23143ae851d1bfa37b416c82d3028229f47ee8aea881f13ec57e840f161d081e27d8207181613ec2d98c608c5313ec2078c308c4b008c57084fb0046081c5cf4621824a06bc2d8ca0909f20a2c2218a4d1f062952145c51305161d7a212c9f7144a3e0c51643d1887e110c526428b9c323f8c530424993ee3f8c51241af89de453c87e863f106a1dac0d78fa905d60bbc62d846d1d89026e00f842507a2053404d84590d26092401180cd102a16c4471828b05a62b922d8c4c70afa18a2124c4590d26008c171857d0516092204dc14d0135127e3af87670d6a473424f409b824a033440a809b0bfe131c1698a368137008c04d43d188b216c4212438981220d9c1c48e2f07a1109600f84250c420534312463985162b82312d1510c4918a617184fb081e2dca312c6230afa0a2c583462389f60b8c5bd840f16b916862de8a6e81d3116404883670b02007409480e90b42444a310c125084a007c2769151029a18662de899d14de29d44888718893f44b450d4425803e18640a684fb08b202fc0938e190ebe144c19186cf1bfa05f46f68023084a110c40e8b95115a0b4c5e144258a26127c21287128c3302fc22c8125004613e40938e190ebe144c0a685bd0886294451188ad0bff0b4c51845bd898e295a093cdef23f204a405483f10236020c0448167005609f4237812705e20bd487a45b5898e2bba296c1bf1fc50e26048845506ce0f442358509222a0e2409a8356881f1474630424995be186456b409b9446131c51440539ad2046c04786e8803f008c00f80ad00a62bcc04d8be7037e14b204dcaf308b2026c5a4832904922fc45fb86a301c61b743708e190e02422c05483f1153e42f415d840f176d15f619480e30886) (ReplayFast.packedGroup 6 0x4de4288b00824b14bc3e241218caa250a08fc2e31661011e1148046813b0a1404e409b850a04da037c1eb0ccd014e18c917a803f011c092809b0372048409c806f09f6007c1a587f31d05007e0238125003e06e4090806f09f6026c09c811f0a261d7c70c87891f7a3a0c029896280df008c4fb806f126904e60118a0712da081c56f41218242011c00f812513fe13ec04d8b0f037225942d581cd0c4e3a0c3c3878f1bfa1cc490385131592074c21d8b988243011c00f812513fe13ec04d8b0f0372047c57e8513037e1d7a08fc44912ca113c57e406f904a231200fc183037201bc15c801f0fb6077a037c047023e060c0dd81c302420d441b381df09f613b43ae875f1bfa38643c48fc1240e01bc18f8aeb0cba192c691412183be070c0dd8121023e011c09c8327102a2b92117c27506ce10ec289875f1c321e2403741df8306048408f804703862c1c1b3835109da1d7c70c878900de2c8a0e1c183024206e408f804712da253c4b141bb8306048408f8125008e281c4a789fc8307487400f4121823e007c8cf81b909da011c26382b90fb613e4630875f12222c8a029c62710b9011e08f8053008e13ec00f919f0322073431381211f06413c90a87870f1e37f435987312116144c21d8275061e20543ed81c31331048608f8053003e073431986430322011c8cf8121102a1f6c23d82b909723d8c4d088470375048600f8053023e0734319919f008e13ec0908f5b1ec21b3c2268dfd1d1a2dec28d8c308243007c0c8811f233e276a037c4d70409014e7b18047003e047c0dc8053233e01bc0118989137a20543ed89970572233c7e0406f9ec626ea029c0530cfa011c0dc84fb023e21743138643242a1e3c3988513098e10ec15c806f0b5a220c33c86170bce17b2037c01f00a619f40dc80470046131c15c87db09f61f8445688f080a7011c27d87e10372047c00f8023233e217431980530b5a19e4173858d0fde220c21d85130ebe38647f1879f13b608542454053808e13ec3f080230372047c00f919f1326256416a89a1098e22b415c4047823e007c011812100a60cc402391010b5e02541098cf307aa38bc235884f0d4e01ba023c1b9024a077c02381ab1ec624ca023c125023e06e4090809b0e92008c023894f019e4774643409b803e467c08f4053824206e4092802300a6026c2d78095042633cc1ec843b08a629d427c91dd1ec20eac49f409b80a6049408f81b90242077c0118047013607343138e830f1e1acc7ad91bb1265014e08f8121003e008c18984ef0d163ce431b82bd0b3e014c88080950b1e010e021821280a706e400f811f024a48748ee80cf00a613bc18980231e5a321c0d589f28243007c11781830372047c092919f0b5a19ec3138a750242413c49e422f83720494117801f023e467c3ed84c7057108be7b1893c83bf049402941838046049400f811f037228bc8cf8047013604848dd89e68243217409086270f1e3a0a04dc09b1ad9048609286b303bd047e0928121023e28040dc8967162e111c09c87cb064e2b2c7938ae6823f048408f81b9045e007c0c184c305721f6c7148b228307007c011895f15be0c3428b8e8d05c6436c17783510ebe1e2457086830b86060a120c44d1ebd08be090811f0372007c90e84fb03a604840dc801f0626436c261921d068204943ed829f072a2b320e9c409096d047e0908125003e064449a8023023e27da090c1210372007c01181d31ec608bc3ed88c6845f27347c189bf0572231c117883b0b56114c32c85a5083d08be26389b483a73d8c00f8313024206e409280231282263490e90db137e25ec05c81d2824308bc00f81cd0046189c0dc812106161a043c786b31eb60c2c0e686270d021e3c359912f048d0486117801f039a048401185ab083e157c0dc812504821d2427d861708763d82120c4c3002e1f6c4ed4121824213ec4b981b9045e130c00b801f0626008c41d81cd0b56436c3ed89230c36197c15e8f3909b61364120910123461d5c4ad41219ec606e4092801f243a0482123c4c3002e1f6c4ca40538046014c49c422f8992130c00f81b9004608bc15c87db0f6d08be00f812509920c4c90e90db045e091c3ed8c4b14ad091e09284c3003e0e5429f422f8372049401188a113123e544bb81d3842e0ca411741bf8f123c6c42e41b98322007a0d3c09102a716ac5ba414d85b20b4c4f140ad8992298a04dca2d035627c2049c369065e054a01cc2eb2211007e049801f01aa049401184f9013602b401c87a10a6e144c1af83270eba1d7c0df84d51c32261c2bc8f61029902b60d381250126026c1fd80ad003e008c0e98f49102a0394073833b0bfa3ee426f84d90276043c32c84930446091c82a41a78126026c0df40ad8136024c27c8023015a15e43678e190db237f43af87910a2606fc29187fd087e217a04dc1250a22065c1458093034e026c0dc82710137024c14581a7049e008c00f809309f20a2c0d3915102f2116406a80e709da300c13a809b0492144c13e875f1dee0dca124c09b0d962ef20d3c28b012613e400f80d50046069c0bc829304920a245798bf516920ca435182171bfa1b8c8ad82e88527008c04982711195069e06a80230fda13c40d3817d0dba38643dc428b8126049427c8023144227ec01c80ad060a11648a88a4904ea28fc22185130ebe)) (q (ReplayFast.packedGroup 6 0xa2c82380c3910617e4162889280ff0c3405684fb0a261d7c3c486830b8623ea023d17f037a3bd2017c005015a13ec12885130eba1d7c6fe8e19005e1a8c074402f815a13ec00282510a261d7c3c48e19003e20640d7830d1d061a0c77a8e950c4e170c09480a9092e1a74121401d85c62dbc7148b7a800b00bc056807f07d20c8c17f84fb008e03ec00e83430e2e1c646fe8e191bda05f400291f8817702ec0c1407f803e1eb4034880700fe05340a080c3024e027426184c704e9030e714844304e901fe0a6880700d20c8c17f8141019a0872034c691003d00be00f8069026e007c034821b005e030c048815301ce007c03480c3012202b419184fb01ca144c017843b00fe32840a98e9f0a22200427985ab01f20a8418e858b00aa466c46b85c30036184412189291ca503e607c82d9087e2e7207cc43f156503963ae875f1bfa38646f6872b1bdd030e034802f015a007c061843b01ca002c7078fe901f23a8c0d9c3eb0a61050621f8443181103e655482d7087e2f22072c0c30136110c3db40c38136007c27d91d10a2603543ae875f1bfa38646f691f91bde050405481290186046c1f8808301f2039418a8e0f1fd232d455082a90c6a0fac1338133181d039607280f98ebe38646f7875d1bfa37b43c4832305fe13ec28e8e8309060d22072c75f1c3215d2061c11909f6144c3af8e191bde04a43bb875c8137200400f4069805e02b400f8069100e10ec04d80bb8122031c2f185ab1942046c308806d19c2127404e8484813702b4017806900df060c00f4069803e201c21d8069017602442d5807f00de030c04e809b098610fc22840c3803e01a4061829f05c5030e19184fb05261a641a681ef187502ee14e880680ff06d48908e3903660df2034c3191242178440b88c3207643bc30b84c11ca2167423e402f803e00bc0348853090901a6034802f00fe02b2044c6f50cf101fe044843b003e127423c80fb01760e5c04880e50b563284266874d0e7a1ae43b8807f03d6081a05dc4190112049c45680bb0876007c16c82d305ca06d431785ad06f20b22034c02f093a007c04e8485015a00bc0348479072e127404888070876133439e87710e9a1ae407d85ab00de01fe03f859918ad01a6403849d013a049c03480bb811e0ba2034c8070876007c16c82e5036a18bc2d6837904d900be00f80c3026e02b428881750a1e030c00f80c7005e10ec19184fb0176023c08d80d502fa1b7470c8def025205ac03480f91ce200848dc8357038611b42eb40bb8876030c00f809989da031c2f1842d10a100be1f4832305fe13ec02380fb23a2144c3ae875f1bfa38646f691f91bde001604c802f01761af439f8004818702b40618089041202442d58ca11c5e20b46c182e48413007c21d8f4d024e0b4c16c82e5011e08242d68f550d3a0b261d4843f177d049e21f84431721022600f821b09f6474428980d50eba1d7c6fe8e191bda47e46f78141015204a40b588d70112046416480a7024d0b2627184dd059247fa061c0ad100e10ec061808f105a16b47aa8e2f19421a74136c3a904d9030e12e830f05c6030c04885ab194238bc6c1862b1085030e1718f4d0186033482f430f900e0ba616c82e5887e210a14ec44304db10fc605425d9032007a127c09108aa0d9c14e86ab08361604319825c819b007c70c878922fe06f46f740ad803e02b409b80cc837b3a0c34e9020826f178c063845903be082441685ad135e0fc2073c3151fd241aa066c01f015a062c3d6880114ea13e4066801f03161eb421f8a60819b007c40087ad0316144c3af851d049d02b600f80e7015a178c1958459177232cc47d81370ff23a6a056c0e7031603343fc83e5013602b40a6c26d039902b627c814d015a28fa0a6c3d10379033600f80cd012216ac650845f11f61adc118875b101d0336073814d03160b9451f84c9148603342638a4485cb007c0c5869105d21d7c1728789145a288c50f8e8305ae45fc31389e10d3a20b42d68fc51c5e3c0478e839a85d30f446f842e585a6147451d414d803e062c34888151e661974691812509be13d42fa87df0c4e0534136c09102a61e0c136414d87a21ecc289875f0f123a0c2648a6681cf007c0738315029a3bac17a821f0d52060c04885ab1942153484f414d803e062c490814d1e9a04f432380911942235c02a85c6829b292c17f8905117a0d0a073c01f01ce178c0638459090a21440c5808f105a0fc47178fa1014a3284257818281cf0b94073814d05d10a9e5a8832517790536153809119423934416818b029a28ba185c51d05a60b6454e42e581ce0b92174c18b14950b9615380910b56117c0c5806f13e602446508153105a3d5471781570cc6224474f848f02d50a9e27c818b145e0f44289851d14e9039e00f85e111f6062c27c83d11496241490040e58666086c048827d01ca046c13181db0179039607380e5012204ec13e892f06de3d9424b83d902ae3dbc33788968187030c5ce429f90a218ac54742938f0e1e3c6fe86b302fa24ac254428b96a218ac5f742898ebe14e213acb550c563012127ca75113a28ba124cbe7176e2fc41ee8ee2848f196c43b8802840f1b446c141a58bc206920efc5e3065604dc0638cb483a707ac43c41c389da0dca0dfc3331e8906ee2808d2c837345443ac418388b2232209cc5db1681) (ReplayFast.packedGroup 6 0xfa4793814d16d608bc6064241800a18b41288a6b16321eb4120425188ce040c1288501225e1b647e84251800a09261698a388387064c0e14241a25e43dc5b841c3800a070c1698103178d070e22c810301d2023c7aa85ad21de10347d983f081d30014895401d800a00740c9817f104d007600282410326092400281930316143c0478f55105a16b47178ca101d221d422c827d237200740e1821508da0d5a074c00501d2301a120c19303160904127c00504932ebc123c005151109060028875000a023c61f8a73150220b45bc8e2f045e328460d422f89fe1a8c1ee8381087a038c72d421d8bbe14ec357844b043108262809018840f001457b91ab171508160028c42840300148b641efa01206820ebc005180105b62d6873b05ce1d6c3b240ef97ba0364124409d976e13145d9409ba2ee07440ae83ea810b17f419d81d10f16199413286690442169c203402f800a2102016c0050059008e0028bd6803b02140eb9186803313fc0a18354800b006404d801d0046108c10d802f06720c5481f8fe907d609a476f85e10b86027427b80050706144c3af878902da466c17f80ee82db006404e84f7013600740118423043600bc19c8315207e3fa41f582691dbe1784002853d13622fbc3b08c028137006401782010039007e10a81a10b46184200cc02f003a007c71e8018810f394c7824019803a007c04e8019000a26545c783510ebe38648fc90ab01522e7c43485e3176249b45d2908d098e2e5200cc02f010e081c00c4087803205b404e84c709ee026c00288c7137a13b4117401982da027426384c3003e006404d80051876021c60e416d8136027427b830501de13dc00283830a3a144a077c0051862276c120888c810f0d9c48685ab08a6021c30e8ce1079d026e04d801d803a027600f802f106500760b6801d005e02740778005130609741038b7a82db027400284c316dd057e0a782ce813b00740c6802f003e20cc0af801d01de02740b688a5005e007c41984f70cfa0a1400288c70a3a0c5a0b6c09d005e007c41984c302be00144d88bf709da178c1a8875f040a138c14784c717c9057e00e80ef013a0c1c33e802f043a0ae427b816d02be228c00e80ef000a00bc04e8209138d057e002802f02be26c204ec09d003a03bc00f802f03de091c127801d01de0bec451424f800a45bc4ed424785f60a1400287bb0e3238642f5857483df00740f7818d003e00148b78c0283df05b4017801f1066001414d409d803a03bc002802f003e20cc27b809d03de091c45c844d103230c2123c005005e20644ed41ef89ee001401781ef189e22e20f7c00518cd05b60c6801c813b0014017801f106613dc00e80ef013a06340afc005005e47c45f78241095102760c689b0803b00bc00e809d000a287204ec09d003e20cc27b801d000a25243b08a61082e16f204ec01f10660074002894914ea02742f58a60813b13dc002844d2176144c525875d0ebe249c70c872d02da29a200ec09d003e20cc00e815f003e13ec0028b7b0ec22d9c20b84c716b9057e36d801d800a260c04e801d000a276c0f789c7129e057a0f7c005003e20cc27d85110e2237f47e089a30e2a065a0afc0050afa26f204ec01f103200760af809d000a007204ec6db02be001446389cf098602720afc51102be48740cb415f803e08740028511124206bc0cb412d9c320c14555873f02590016002815f048d001612381ef003e001431d90c91faa41ec0ae824f04a2081c142883684a307bc00f8691000a0944185835084a30b4c4d0424f8c76007c7ea90c920f605740f780051066130c2008a9f05aa2eda0a0c1411281091e01781ef0969087600c801e8413147446242078a3a0d420f7cc5d003d073e31a856e835f1c5414186c505e606bc02941bd8cf619e417390cf219a32b47b6816a835f118c41d81cd039e44020c1d0cf0cf105f6197867882a7173c2a38e2d10c5048e16081228283036c50a41379bea12a2095c2170ded049e4b381ab12ad039633c867b0ace0b12021c5ad024a1eb419d8fb90bfa1804839877f0ca6085472980e508c6025402141258cb619e2004c8030bea117428485ab0b46002412341218ce23b2c3ab41039a4617d4092865d066e3c9c84a82cb0b4623ca01ec601007a17c207cc8d31ce618cc46840e98d3a0e6a073c45d04d60bc41758121153246c409540cd842a0332072cf271732155c11185ad0aa503363098617018717d43f240bb85de4152056c45f0b56024465086b707b208c48b58ce08133117c2d586b70462030a03fc65921b901be5718a9703562df2023c5df0d3d00be0c88005803e00bc09b8047003e00bc00287ad00fe02440a9806f1d3e45fc144407f805e007c40087ad008e001405684fb04a2144c3af806f1c4e0c544654047803e011c03f80c7049d01fe03780470122007c0178005015a13ec3d6845f02a616ac650835906fe2fbc388843f07ba13547cd8103085d011e00f802f026e007c00280ad09f60944289875f1c321e24023806f800a007c01787ad1002300a017c07f005e007c0378455017501be03f806f005d01fe00f80ad02ea00bc034c0c70bc6116404c84af105a0fc41f18fa0805f00bc0488005015a007c03f828b00d216840a98e9f22fe1b743af852280ff00bc0488005015a007c40c85a100fe10ec0a985ab06da)))) (q (q (q (ReplayFast.packedGroup 6 0xc7405a833106aa0634411834885b70fec05a840683ab021c017810703a90906854834883ab48740e1c02d01d1041e01781072086487427881bd8132075a0d7c0d901b612d2083c087005e041c01680fb032e0b7c120892509b2136c2f088b505be06bc87788ff08c506de07d8350820f021c017818d0b5a45240db840d05b6112c05983210daa1cbc1fc84990b8610240e681070eb618f41db82fa836f06340168509036e16b48a481bd05a611320dec0b3036e156428781cd0c7a0b4c31d8022836f03ec0c6802d0b5a45241fd8395075602cc2ac83a5039a18f431d8382805f021c0db81bd031a00bc20541bd81f60ba40cb81bd0fb608120dec1c3005e0e2418285ad08ba10b47e091c50dba111c70c867b0c863eec33c875b037a12a462e86d70b89070e01780fb008608120dbc45d010e0c9401782d5071100be07d802e810f070c1fb830f08ba125c043832505ae103a043c4fd011e1dfc4168f5503aa06dc285845f029a247c043450b8b5a0b9c358873b0736191c38f44fd881e062c174845d095e0b5c19286a301c61b8c381800b06dd125e0e183f7081508c610d8113022e1e940568262836708c40d9440b87121174169840e87ef070c0c8830e8387070c0bf88b5059d070e0bf81c312421904363904306fe073422a91f5093e033c28e876905350bee06d82fa86a302cc28e83688247048c17b4321805a102c1ca42db89fa10bc16d81d686070f7422083f6852b129c0cb82330a16075a119c02d09f507fe192834b1f060c720b9c25b1d0104be1c484071f060fea07bc0fb032e3f5410240b5816a0fa411480fb005a03a4067835106060c8410381ff025e05cc63a86d50da61bec383828704660a54207862712fa112c0e680f708120d6c641412f816a0a440978c85089618fc207878d046507fe19587091d823b2c3748ebb092e07fc097844a86430d4401682d901d20c84793832286a300b407d835101d10c8607d802d01d20c841a8c395032e3c5c127432181f608a41f480cf016a0c841958d0f0dd23aec5764321823e085c19089d2823f0d4408f82d905f5147605880b9093d146e11480b11f29145e3d1880d00924882289c5131a120eb4688451387420e64686451183ae0c84164450f85a611ea268c48109a1114685582e282df0bfc855816f07f604bc2284509881a0fec169847c89f70e542258e29081d13e607b8377007e05aa27bc0b306390976281825c89e7010444444ef89de0ed41d9839f18c513be3da83b90746376226ec42308120b9c3d5828e89af46641d183b91b5107fe63c81ff1889026e04d86570fa10f2e2ad85610c2d0e4e1c68393249909ee329863520ca09ec33982eb0b5a15721bdc3cb007e0dea268c3ad1c6a1c82002c0050d0d05fe002817e874b00141d244cf800a493a266c0052379132e00291548993001487d44c7800a1342261c005133d12e6002897e896f001456744b5800a2862257c00516ed12a60028c2c894f00144d6449f800a270a249c005099d122e00284ca890b00145c0447d800a2f1a23dc005178111de0028bba88bb00145ea4455800a272a228c0051841113e0028a64889b00145e5444b800a2fca224c00516d5111e0028c368887001461c443f800a304a217c00517f110b60028c3c884b001461f4423800a294a210c00514b9107e0028a38883700145154419800a291a20bc0051289103e0028bfe881b00145f54409800a2f82203c00515b90fee0028b9a87a300144c843ab800a2e821cac00517150e260028bac870700145d7437f800a25aa1b9c00515d10dbe0028b1e86db00145024369800a2c321afc00515ed0d5e0028b1286ab00145494351800a2a1a1a5c00514f50d2600289ee8663001454d432b800a2a8a192c00515790c8e0028abe863f001455c431d800a2ac218bc00515590c3e00289d6861700145b142fb800a2d32174c00514e10b9e0028c1885cb001453942e3800a30ba167c00513b10b260028b788583001459042a1800a306a14fc00511b50a760028c06853700144dc4293800a2e4a147c00516b10a2e0028b02851307ec0fa8d628507365c0f68d7a80c7018c82542758bba462a136c3eb04cb101c134425d89d61462128c955129623944a64249a3863ef2117c0b1016629e2100d0931d29070e00289ad133e0b4c4c8415f865e057a056c2eb0e45026600288748033001400e818b148e2e2c1828bf9169a0ca4034801915ee085c0818439177500660028b4d17f2291c0818bbb000a038c4248beb07ba00642338bf3013227745f0406983ae0076002819302fe00740348bad031629c4056800502fe0802056c005102a3c9c61b85d516ed01a60c9818b003a070c0028a2b174e02b440a8b811f821b7470c82490f5a0264034822e8493001456e8fe3173609c412840ad800a2e9c5d0824915ba1eb442480ad045f047c5cd822f17250926002846709fe09245c08fc10dc61b947e88b9b04e2047c071870284933c9c691881f023d070e002818b032600740e1881504920b4c5e842498316064c00e81c3102a097412482650f5a02641698005167e08bc5e0426585a6001457485c901720b647e3826515350926002881504910996313873a84bb001440a825d05a62f1a12ec27110920946002912b048316b40de41c3800a064c0e18241186629941698bcb000a) (ReplayFast.packedGroup 6 0x39c33e8053005e454422b821d1fb10276692868d0c620bbc2f440578cfa014c01780e7032a011c04e81931e16033c0cd80ef008a015c18984eb031e001443d866f0d160be40b886cf0a66295a077c0e70b3a19f4029802f071a064c022860b1a4a19bc64684a11929027633e8053005e039c02b8f23008e16b47858ebb0326140c12e8fd90c160d4c038819b03c61f2426740478cfa014c017819501ce064c0c78f0b1e4600148a4875b0cf619e431e812708ae0dd40be80471cea059c1cd809d008a1d0c2e6860e813b12743ce886f1ea203ba023c67d00a600bc33c867b0c7a05f40739149024e115c1ba85151e1610ec3ad81950326063c7918189008a3b9c3ce812102d601dc04e820b03a6011c557409d8cfa00bc2758f0b0d1a0be40d18513013a070205dc0bb0f82266c16989a8813b13140af8143013a2dfc4cd8bc501c21fda0e0c1470382043435f8e191102131451a82d3144d070649f893b0ab225020d1c313033605c436786d51bfa1b047e0810d127904860b48f6d0736083c090418981ce19f4029802f09d63c8c00287430cbe173434682ef0b82138c25d8e7d118105f647082c482bf057c6a383991a9d057e26383a11a89051e0a38931127d049e002861482430c4c55782d505ae2e0a077c20f03ee2aba073c67d00a600bc00288b6817702cc0588b0880e319f4029802f09d60014305859d0b5a1a3417580ba80a7014c2e685d902fa01c427580530c16167415e9229108901c68d0817f032e094c02985e102fe177c2e685d9066a053c0af8861057a07640e0807080a7094c00291a10c26183c2d585ad00a63aec07380ef02fe01c2077c59d0b46001429d90ad0c620bbc47540e7800a183c2ce85a30c2613ac692868d0c6219bc17682eb05de068416682cb04d208942094071819e00f40db8c8105b6081c16c806f869602d418e40539e1617ac07740058cfa0014037817f005e212c12980710b5616742d6860521fa468409080e71002014c2df8602824301c433e806f005e14ec85682350cde0bb417582ca81cf00f475d8051019e06dc16d8c8b191e324c64083ed040e0b6418e40718cfa01bc01780710bb217340be406f81ce01bc09086850cf5048603784eb101219e2073c06f00e3001430b406f800a13ac28c850710ae09747858f230b5616b43028ebb03723a146928f410d1a087411a866f05da0bac17c805105963c1c0c9804501ea01c40b4816700dd01c60678fad189226244a982d9134901be15b838b085201bc5e28b7f024e28d490c90b6800b181c33e8005005e115c2308f0b08b649240cd84eb0d1a0bac87e81a30c7a0dd411a8fcb0c12011c74286b10b0e3aac73c87fb0a06039c301800f00e23dcc0c48f51095608340908ab5016609444994005834618f411a860721fa1824002845708c23c2c22d924906ea066c02388e91d09066e28d8f86808f0b3c4354005909646840d182350c0e43f430485ef02fe066c2f58047007a19e43318ee7008a0a8400280db098a1122002c03d008a0e0467f8ccb0e6a1ce400284c501ea1c14224826f0895066e0bf81a30c7a118c1cb860723423f2c304916102fa19e42df82b31e6a066a159c0530632025415f91868337011401e81b7019e32446498c7d0a8a066c2518c891c5e32320d1c607039a068a11ac63d0f61068e29d8d2501df05fc23140dd8f2a0bfc69880571c0a03bc06e8a4d127a1efc50840dd9a620c4c3ca80dd136625dc472896305ae254c15982d313110376698831301ba14140d18b53064a2bf416982d7172208d455341a39a62381417f90b681df302452a90b71375015e7918d310626015c3278b2903460b4c5a240578326063c42b843b1e46068c698831309e2039c02b804506622e0c51f89a5238a03ba198c4f11e16063c791833114462b5c4728b90866334c41698312864b1a8c37180e30e060aec0cc831386260c920ddc3dd03750c961928bb3032a11ea192c997064a38345184325831e11ea189c19308f50c3e1bc924506ed0b7e7e08422859f0e641d08d9c842f00740cb41cb805a00f2083c10703a9060e77d80ac820f0c4487281070622436c164410786223a2462e8023020e07ac0e5410798ba00b43628183020e0e0a0c1cc5d0645041e17982f106223a24264824b005e0c34016818d0b5a0b940c18425238a3f0422186dd020e19ec3c4875b0c4e19fc36b85c320e5060e2d6802f030619ac2e880ad01521f8c81341cb86223a24125802d03963a9c8158ed303f9072e0e580fb031a092c0168ff705aa106a0eac1910079041e33c87730b5a1a92043c5ad0e763f5c3ad86430a820eda01ec03d059e18ec86484c3031a129c169909707a100f6167803d093e105c043819711ca31741bf4087807a127c20b84b9109e1eb4793801706fe1c34261403d859e021c25c8f490bfa3ee430084e10ca6085401e85a30c1d021e16784f1061e0c3420b808707a2041c25386a30dba38648978455102a0b4c261410786521f6c62e801706fe1a8c10b86dd08723864261912f102a1152043c2cf1036065a036c06d19c100be0178087020e075401682df0626014c17986c4860b0c1417f83948627041c0e1808685bf00b4074802d05be0da42038373031a208c1b642df805a06dc07d80cf0626468c16f8d0f090a0fec184818d21b2106a16fc02d0696)) (q (ReplayFast.packedGroup 6 0x475a010c569004200f4013804b19461ac41dd851880eb01b4010804b0d620eec75285690b1e1f340e8807b013e028c2db8075007a328c013851880eb15a4025837d0316046c7d9823d07b604f42f6864d00e9028e2b4804b0d620eec010806d00f6027c1be8ea50b1e1f34051811b1f6608f455080a70776163c3e6811b03160df40e880751efd029e1dd811b07ce034455b82eb014e336c24382a8814f12cc7bf40a380961ac41dd802100da01ec04f80a3047a033a051c02100961ac41dd806d00f6027c2c780730146394c11080a70b72138c0258569007a328c1be80f302c6222a079c7ef0929028e010803d004e15a40258ca30d620eec036807b013e0df4039802b08de3d5c272409f8b1e1f3403984150806104408d8529007a03cc015407b8d623a941dd90ee80db012c35883bb10ca027c13086110b1e39dc0368e9f0822027c12c825f0042012c2b4858f0f9a01ec08084df014604d40e3823b0c9104d613c82971e750406208840309ca11c42eb8cf3052e05aa079ce53004e442a04fc0f300da3a7c04f85e31d3e33cc2c78ea3042903ce2c78e76813f15a4358806d1d3e027c07983bb0b1e39dc726858f00e63ab44058219083a12f41f0834e81e739342c78e770cc6225a04fce4d0b1e01cc1c7407b895a12cc7d8406d80da122403d804b0042027c09a80a380e600ac49780a5007a009c272409f80e6012c03d806d091e21946da858f00e6394c05284b10ced01b62c787cd02d6163c03d8073030201b4051809e80db012c358858f00e601b4726892f0296394a03dc04b0d6200842c7807309ce123401e807b125e394c0a588d680f7163c358848d0042139c01e8e4d00db235c0ab8e768043012c35883bb0ad2163c3e6807301f601b4624802106fa01ec0808e4d04fa00ac052814301e61e1409f4143809600842b4837d0b1e1f3435883bb00da028c624413f89ca061c07a41018b1e01cc05180f302d604d409d8105014a336c01380ea81e7058c0c0809f09ce03ae0838196813f1254750809e814711ac73b407b804215a4025837d0b1e1f3435883bb00da312407d807319e63dfc0168181004e01ec04fcd03090d01ee78a8e76804315a4025858f0f9a1ac41dd806d189203ec039802119e600b4651802700f6139472983e107c6340c0d0802b01e606140c0828104b20a5a03dc04b0d620eec2b4858f0f9a01b40108cf3005a328c0138c4909c601ec8858e7680f70084679804b0b1e1f3435883bb00da3124039802b00f606140c080eb1ca6393425582dc80f7012c2c787cd0d620eec0368c4900e600ac051802119e603ec03d829704be03d203dcc4902d612b473b402180961ac41b385690b1e1f341dd8ea500da31240d8809f0042028c052813f00f6178c405407b8776312407d858f00e601ec08084b302d504067d884e503e213a418891db032d027e2c787cd0776312407d8073005601ec07880f302b609843ff874280f70eec73b8c4880db03ec025858f00e615a4080809f0056050c828806d080a01ec729406d88e611d40368740828703ec3bc41019d4a012c2c787cd0d620eec4328101072e07ac03981428203333c62b81011b65009e2c78073004d050e2cc876f19a63a64249412780a63aac30a412187520f6400540ef8efa0e4a073c17f039503767178e7704c502ee1c0800a813b002c1cd869d03f901c6322863504d9015e1eb84ef0015014e1e98255001501361cd800a808f0d6c005c0570016014c02b800b17ca011c5ef80fb1f7e09aa023c057001610245f28505008e01c40cc80bb00ae002c0028be3061a3eec36784d517ca102432784351689011e18980bb07d2015c005800517c6102404e8047009902ee005805717b610243ca8be4813b002c02b818f081102162f184571aed01c6005805700a7014c2044057832a064414d805701620c2403886dd1c323a547dd82e7243a0a72038c19500e20c5c0c6842303220a6c150910d0d460c4c042828e80e306540c6842303220e9414d805700e206ac05883091d2a1b3c36a8dfd0df6095a038c19505ce46840174057820e0a2a005c07100ae002c04e818f01b9015e038800b00ae140c7ec8c0b137a027485d8b5c817317442fa8612816f17247f180b91da10276005864f013a295c706800b016e064c4de40b78c9e002a04ec18f001501c60c9800b80160c4c08182a08017002c16983a4801705fc0c5800b06260d04038824b09b901c61478f270541002e038800b087e0f94150400b8316108c038817f05ce0a7c16f86dd0dc61be43c4809d051e0b5c18b800b1eaa0a2c0d480b70e060bf414e80d5015211641f8409d82fe0b9c15082710f5a0a7430f828a80e30a4c03882d9062d01c615085ad0682049400e40578542063c02b8be5182e0a8452b84ff03260bfc80b89bc80af06541504053832a01360c989a4808f2f6c1248a3e804b136c91440058242039c33e8053005e064c0c78f0b1e4600140ca80470b4616742d68ebb019e015c7ed860b00e20dd469281e3013a18c433781a1044a0094077804d046d009607a8147004a367c6d08d7d1aca3324116824c804b00941f9891301c63342012c02516722d1c1698b2a80af048402b867d00a600bc0c98f0b019e011c2d1819501ce3c8c12e81b9008a0dd409384c50175049e64783a719150276275809c8243) (ReplayFast.packedGroup 6 0x2c416040dd9d2a1b5437d851107060b241608287025500560c581cb002a034e1c1824703ad030e09280fb031a026601e80c3005e19f411980c3039601fc04c40c3839601fc221838300fe034c28881cb060a44bc70c87190686030a069c1cb032e01fc00a824f018503360028204818708f401e407f818602e403f81cb020e01ba061c07f01a6065a05cc0dd0cfa002403f82b9007a034c0af8141020611340e58fc107561b741698e1908963d6c083835680ff037433e800900fe02e422c802b01860e3474291b301d9030e08c809e817302e403f80cd04f6184c30b85f90185033605c80cd103604e2066c0b900fe064413d80e5019a053483781a4819b03342fc83b0834b06940f581f1008e05f46cd41a5801206b2072c5ad1732185444182e1139102f605e85bb0aad02e60c8800901a604e400e84770832112c21791c5072901fe08380090f5a006484b80b9022e0394832807e81cb0c5417880ad034a0a942e8860b01c902e605c82c5040e073c33a41ad8896057c217407f92360c5403f8d4b0a8243c20d2c91b062a0bcc056823f0ba2182c151880482bb182408c804c81bb040c01740d3831a062c0e5850d067a04e4017867d1faa18ec0698fd320f6149c2d180e902ba0374113906101ca083a014c69d242d009e014802682df13a472f415b9a0a35b20a8cda5028636c201dc03b063606b20a7c20905c9051e2258047081904e609c80051e4e205465d84fa827300248648f271976085a09bc17f007900864168f5500ae00840904125831600f2091c51d248d047e6d28db1028e3162084c24902b60422086c0b1115d042663280f7827e378a06ec31b024502d60dc8185036101be002802b0b5601bc0e6883b0c2a220c09c81c6814b00ac2314079836e03ec067818d035e3ad2037c02b0b56073430b8883040e10042f2402b88b6117c015803d08a6041c06780788057117c22d803d08a601bc01580b3081900ae22d845308be00f4015806f09ee072c07b845b08be00f4059806f88b6117c015803d08a6029405a80dd00dd02d61af80b50819037622d845f0396114c015803d014a0b6416d40a588b6117c01584530876029406e81cb007a04241ca82fb026d04260e5803d02121b0407b90af023d042636a812501ef0b641fd40dd88be116c229802b039600f421d821b01ba042435f8e190d2a049407b840d034a05ba06ec21b08b6114c06a87d305c6116c22f81cb005603a421d845f08b600f40e583051f761b54360810d00ee1cbc10d80d50666395c3048333060645841ac80dd07a902960e58305007a10ec074831d06aa0cac7dd86cf026e37f406a8241229a0c8a015c02b08be114c067845b007a01e60db8c9680d702542d7821319e620ec0e683d51ea201547be402b88b6041c22f845b039606f401585af012a08442cd845b08be00f4017825701a601ac7e180f30f4e075a035c151047500ae0de845b08be025412b85af1c0e0cd40a791830d7606d403582110056076405281ef0c0e096403c851103ae0c6410291d320d907be43081e98a8207ba0dec45b08be00f4182825708a606f4703914d0a22075c1a187191c3211420dec45b08be00f404a825708a616bc0de8f371eb245cc04a8211042645a42c482390cf207a441e41bd88b6025412b85af04ba06f483d821084bb0ce472b42598bea1a6a12bc45f08b6065a12ac3c10c12099a129c67b1c06029c406412787621a84093861507960faa128c18518bd093642a82eb1cad092e1258cdd02963362125c13d02ae335a124cc6b02ae31920aac1552459026e160809b064508f6002823282a303ec0e58fd5002a0262082c33902a21ab448f8f7d11be11cc082423b9faa075a11bc6f30e9905c611b817100f6314211bcc550016366a11ac23518aa056c6d34235829605c4629422d98b205c46de4145828a068a112c025068d08862b8818983463a1c0c4421d8316108210cc1950079083603e81811129081e33d8679038e18520a0c20d14b2081c4a08a690882113c3278141000a1ef4533420d889e1e5453442078326113a0fec2c11f060b8a0f8c44d05ae0c7a0f5c31d081a0b5c23e41e3815a395a0e9c03d0a0a26c20e8c5f70bf60fac3f7887c838f186c2c241c19936128c63f41b99b3a050c6d441b182ae36620c1c2f305d6060a0d5cd7f028635f20d4c3970b25068e1cb849283430e5c1b1419b872e0d820ccc397091506261cb8384830f0e5c2cc400b875e002a0c2c3ad001501f603e800a83031114005417d887a002a0b8c3b50015057e262800a82b70e8c00541578742002a0a5c39f0015051e1ce800a82870e64005413f8772002a09ec3b30015037673180dc826b09dc90b4125a1560c82080cf4309e500761a0801c81e7486415340e78ab60dea068c6eb01cd031e79180e6801b0c3400640bd8676154a053c55b0d1d028e022919f0571027e0058fad00a2135a03dc3a7001501d621b84d308650026004812480e7361423587a880db011479c82b8809719544424029894612846a040279a6a12946d74021809615a4039858f0d621f341dd806d00ea3934010811b004e0df4014827d017900a603a8e4d19e615a4025802706fa163c0108ea500e60e3c1ed402780961ac41dd806d0b1e1f34010811b00e621940638029082a33cc308802708e6394a013c4051f6a))) (q (q (ReplayFast.packedGroup 6 0x17f43b690f505ca16b404380ab005a01043ad809a805f0abc01780ad01560db419380ab015a0db481386e10d821b7470c80d9005a101c18380870082005485b912f1dea0da41ab812900de060407c810b199a11b403b8126815b063404340a3805e0abc05680a2802b001405780ab005a02dc15780150166028a05bc087015e02ac016802f031a02ce037836d035e060470840af82ea03ec07a889a815b468404340ab820e021a052c02b1175021e04381c3002a1cca04cc4cd002a132a043c0fb032e03ec04c873b0c8e189c05285c3002a00bc200863b1f8e02ac19c808702da04140db40ab802a00bc079900d03ad029607d8099080203ec04c81970c7600542d6875b0cf203ec877860f014a032436b40a385d2005422e407f9ad63a5203cc473068d01d623582150a8247942dc84b0809f36940058c58808f0a241414007800e08644d34007808e262c027893f007a271c003833701a2271432787ab12f1001e4e380071331011e4e3803d1a6226641698074800f013c49f8007007a011c42b89c4808f08644d382d7008e3d3c4aa4047809e24fc01e864f04320abc03c82f3008d01e610c89a7009e24fc01e864f12f2141434b85ef0bea0aec35182d712ca1b744aa8e191d2a02a413a82c480eb06544d340718b5a115c034c883040d013e0c7803c8083001c014843b007a041c84382c0802f02c401e40078052001c327802b0172029419d8175032e005c1778344802f3fe40874007809e00a40048045005602ec00b80d9000e1e5c0ba80f51995005e03880070a0a01a42f780410d2e00a422b804f05e6005c0234071800e141403485ef00821a5c175802908ae013c179804700e205d401589750a020f7403c8def23f204a4054823f0d3a01d436e870f08ca0024727804508ce25ea03ac17500e901e63678dfd00eb00248f34071809e001c22b8029087601d4038891312ba0f748fc8ec70daa260439784eb1dc901d64598db9130d01c60148017805610ec28080e307ba1a8c3708e45002e10c2023c9a712f2011c4cc86a305ae1b744aa8e1900e22594169898b0562031c4e24071934e3c2c4e28e950152385c169898a80d3001c698804f087600ac014800708ae01a40ba80710a020f74004804523ce02ec4834071800e10ec015802908ae06ec034c979008e1a8c3708e4500ea005e05d8009002d013e0ca8006808f038c4bc4007800e00ac05c8029007a05d421d8047020e01e406c80f500d213b46648e1107fa12dc2808839041a035c1a580bb01de332a003c02902ea03ac01580b9005210ec02783e900d200f406c8479061a38440168695096e101c28080af01560ca435188950dba001c70c8789025a3bd4393855106ca153c33f4069805200f406c802b017210ec017819f06de12bc28083290219013e01480a4808f1d4c014c04f032211840bf8459005201a4023840d06161eac10e406986de103c257802f11fa005438b907d05d1011e7c18029009e118425b804702fe1164015818b06da0d347a6812e809f118422c80290876013c034802f05c602dc16040478322118403f817f08b200a402380690a22081417181d7117e0b02023c46108b200a4015843b005e011c051835e808f10ec015802908b211840178071008e0dca038c461087600ac22c8029018600bc16b8070814703942064047889a011c23e40718696028c06d831c80d300a4230817f08b22a040ff802b08b202b403880b31b4a1f1c03440b3805603a2038c461005611640bf8029032202b445680df06660d640a382d901da182c6e1811f016601c41fd40ed805622b406f8359016903a60288da4808f011c06d40e5828e036e2e483dd07e901c62ce860900520444758826900e241d2056c119015a036c2fd85f702b1036e056811306662adc133826903b60774111813b02d61fbc1638676815b044c199860904ce09a40ee852b12d1013e23081130fa6088c087807e8053045c089804f005202b42fe81e2815b00ac22c8117009e090c34e811901b61ac4061804d1da63e1400780ad2279013e089811701b6030c23086070bba1744014807f2082013c08090d703c2003c7e7818281bb0c54122860f05ea167444740db88c2041c1188029013a002400c409d8ff201fa034c09d0d62360a014c4610186116408b811900d2036c19181f3062a00ac35880dd04ee00a402680ad84ee182c2c180ad2132218444740dd923600ac0f08ed3001e0de402640db822e037408c811308b200ac11886b101b501a62308107018603940348107093603a2072c0dd0232044c08b8461020e030c22c802b0d62036c476806881b700ac0f1824d0c16036a06ec119022e118406186070c12037418a891b196a0914260821f06461c2c6c140dd8056116408b860704861a74061815d0d6239e42c38231001e22ac30140c38232030c22c802b0b5a3d5406dc69d0099030e08c802b0d62461a059c047088e17241ab40a3863e011c18e4015802a063409c4015831a005204dc5ad0762185c2ed88ef04150056002818b002a028c14a822903960e0c16c809a81470054061818b119a00f406e80a90166072c051803d03ae0b8c28883050bc6423416480db030202ec072810b0d821c6c1a140e580fa0c8c2d680ef01ed0376288818b03960c14066820103ad005600a818b03960c1401e80cd01ba) (ReplayFast.packedGroup 6 0x35cc6f081ed006500c615a81f50de225444f180d91949008e6738d4f1a4e354c0fa923a803300040b3803b00de005c04c80e702d212741e480490046353c6a8857303ea151400c81a280470264073849d00ba0ad40118d11023a0512011c725046e068a00bc03f00ce0efc04b4003986a2472000c0010046000c766867880070e44011400182d2059c01183c30092000c67e806f00020f146ce4001870e019c24e81a30e8e1d142c886e70dde1b242a580171ade352408e87251b1604cc43382af1bae38dc1488483000204c200bc545093a068c39e87710e8a1b240c381a903ea15b46be8067093a04cc15780171f4e34ca00bccc90aee3682001c0230786012404683c5070e019c0b4806f02ce00b401d849d006a00dc2a481a30e8e1cf471f87710dbe014c00b800303421bb44098d6910ce33da001c49d03461cf43b886df0e8e1dd40008003006201646748cf7028a0abc09940598a920fb40d4851f0b9608a463b80cb019e028403e4017893a068c3a38e3f0a92345c67d8cf119da0fbc099886718f60abc690801708fe32a40d0805900060512029c1fb030d00de24e816700de0f1404683c3009200d40b48d151a3a0fb40408cef00a600da040c169093a059c03783c5011a0f0c02480351a2a34740448d1f07da33ac033856701010226029835c810334742a78387093a1d5467c82b500ba068c3a387451c7e1b24040819a806b1204268803503321d1c71f85910342150c2aa854f1ab2022c6bc40238112008c01583ce811739bc14281c48047059c044808f09b601041e680228113059c047847109c6136c25f816900de0104456891d016a15fc011860b0c1200242d1866f0e8607a42e08eb1018a35b40ad81ab03da2a5203dc07b027a022203dc08b029601ec6e5408b813a373a037c083012a022c0b4806f0b5a02a633c8ecd0169028e0a080d9131902760a18dd88113055c0c28dc880a738cc0d140498092059c02983910125014e33d855f00d1012604e804100ae014c011906f009216ac0448872813b04842d5817080930124361407980f204f40ab8dda80f3377c0a58de4801b01e4006407180e2003204dc16f00190266916800c812708940064085810a0032048c1550019023e1a3800c810f094c00640839162003203fc3df001901f66fb800c80ef09cc0064025804a0032037c30f001901ae28b800c80c71fac00640579fb20032029c829001901366aa800c8087174c00640418a06003201ec4e7001900ee0c9800c8073141c006402f832a0032016c18f001900a622b800c80471464006402189d6003200fc4e90019007609f82508033382c2cb401780c61db200ac3d50099003600e8019007200ec0118277019a007c18a8015007a00a400b802f1de2003436e80d5029d007e00f801d8042007401c803b2272008a00fc041003a00ec0108015007a00a400f804300a600b46c140538e1216ac758817080871c24747804300a632ac0078f8480870794757401f808200740108015007a00a46b681fb03f2010c747801f18ae21346d492230b12109c6df401f803a00840218e8f002a00f401485ab003e08d2021cd6d008207b40fc8757003e3132020c03b00420c8a00fc0210072007400f803b004609dc2d5859d0ea2488c020866f05960544175813480830aac0b2822a8077027400fc01f0012006600a803d0072007400c401f804200e4069401d802a00f40c8806b002a00f4014801d0532008c01081df008217dc19981370076168c00f832f0cea09fc31a817306360bda01dc043002a00f4014801d0532008c02085f70bf601ac03780df017e00840ef8333026e015c0418859029214d412d803b1a020454405406f817e00a42d581a720ae024a035c015007a053400a803d0052007414c804301be109405d806b02fa0b8a035c015007a00a46d340438082005401e8029003a0a640118469002a00f4014801d0532008c01085fb0cc60ccc24d8f97115a15dc33b827f034e15941364041802a00f40148613003b008400a803d0052007405e81910045007600e8015007a064479381d6803b005401e804103ba010c1998547042a09fc7cb801d0f3619d2021c04103ba0ccc00a803d0086383c2a0801d04fe3e5a021cf2703fa0332020c0410cc217ec0df4041866601ac02085a30c0a2d82020c33300d6010c020406b8cae45e2021cf2700420fac2b187570645010600a803d0052185201cc01503a900be00a803d032204e40eb400d802e0b940668015007a00e474a80a9023602440118015007a22b400e8285019a003438b802e801b140418080991bfa0674104817b001a057c21240399c321c64017c099077a0332011c023002e0b92011c015007a00a406681d7060247a401187170e3237f470c820923f2035405483f105ae0c8a016ceaf23d614942938cc080430054010803c803f168c2ce817707d6261400f4021811e00a42d68020802f049400ac087002a02ac01680fb002e010406c802f00d616b402181811106185430b8ccd0bf61e64105402f802e03640438041015a02ac01680fb00de060466691b51c3e331462a8c9700fa02c41a54017805e02b400a80ab005a021c07d80a306da107c744806f05de060400b874f00fe035403e8ebf069100be04380ad002a0cb405580fb055e00bc058834505de048c64b8039240a)) (q (ReplayFast.packedGroup 5 0xec016800f01e20f1c6a68001236602ec07e8cca8013001c00091b302a1001e00080070cf23b9c0844007800600a433d80a9007e3c22001c001045a000c003807b05a219e2003c22d0076000c0008751001a059c0178045000e21b2002c5a30b3a16b484c82c303a20992000c01f00820014010803d08d6000400580090922005431986430cf21d0c32f8f7300ea183a005c0830082168c039866f00d5002600f80830042002c34e800907fe197c33c400b801e0072004c0210002002c0418009003e22b401d80990086024400b81e703ee256a010c083003e00843e380510212007c04189170043000400f804e8037432c4ad400b803e002c000816300363a5c010803d08d6013433784948043020c00f809e803719e402a8108802f16b433c8055002a1a74109400b800205ac00f80170e7616b43c0800a802f020c00d8021002d006e0b580410106007c01e8d85010e1e04337800a802f00bc016816b0082012c0418009003e22b401d84f90016168c0b8809f0c1216742ca86d1055a3d6400d8255002e0cfc06e4017a0ce432c4ef801718e1008600f804920de182c005401f805601240524017845e3e4a001c02f007e000c073871f0cf5000e01d8021002e020c0228057007e059c1b88fcf00e21bfc04b872900b60194013807102d2009403b86330c4e015c7e784790076020c022803909ea001400f80630cde092c00188a703660fac0bc860d0b86054c07080230cfe1e3c3598ef5051a0dac517402394ea03644ed4003807200ec0e9820303660fac0018079004610ac0e0402381fe02c43ee8a76804300fc3e3801d9a8644c41bc401985720084036400b803a36740058c56802f00043be4007830205f4003400d80ae16b404284e100fe000e08a8fa2800301bc00081670076005c04c80310792003440880490066008c00c80e702d212740018d8f19ea357c2a58737034500ce3848e9f0182026a018c023003200040b3803b00de005c04c80e7007e05a44568e9b0e3e24746af8d911a5e363c67a81fb0065008e00c800102ce00ec03780170132039c01f8169005a12740118031006a1bfc74d871f0556055c6618d611b2e0a3424180a2806b059c000803b00de005c1e480928063338c67c805f0442055a011c167007601bc00080170005006600c857b00c212740c480190002059c01d806f002e0264073803f02d200b424e88ad02ae1bfc74d871f0556008c6758d291ab60a340f68a9080470aac0e482b5004607b4023883f19dd008e15a877b12a2278c06c8ca6803300040b3803b00de005c04c80e7007e05a4016849d003222b437f8e9b0e3e0aac01180311a22) (ReplayFast.packedGroup 2 0x616ac0158001000a194433c4005800600ac0e685650b5601a2001c00300760004003860b0032002c0018007005200246a1801100760144016800f01e21a740098d4d014e00042d6816b02c22054295801b0d9a0012005c003000e00a40048d430022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28529 : (runProg 6 (evenMask 217) (s28529,get4 s28529 0) p28529).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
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
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h46 h60 h63 h64 h76 h80 h88 h92 h103 h108 h120 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u13 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u77 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u61 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u125 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have u28 := (R (R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92) u128 128)
  have u44 := (R (R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108) u128 128)
  have good : Claims4 f s28529 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4251 u63 63),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1018,Z5215,Z1018,Z1018⟩,⟨Z1954,(R Z5746 u63 63),Z1954,Z1954⟩,Z2831⟩,⟨⟨(R Z167 u12 12),Z4463,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u93 Z1299 93),Z5327,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2151 44),(R (R Z6947 u24 24) u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R (R (R Z3181 u46 46) u61 61) u64 64)⟩,⟨⟨Z360,Z4651,Z360,Z360⟩,⟨(R u29 Z1504 29),Z5467,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z7230 u24 24) u88 88),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3540⟩,⟨⟨(R u80 Z755 80),Z4824,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u39 Z1770 39),Z5593,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2604 113),(R (R Z7570 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4295,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1082 93),Z5236,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1976,Z5797,Z1976,Z1976⟩,(R u113 Z2933 113)⟩,⟨⟨(R u65 Z227 65),Z4507,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1352,Z5367,Z1352,Z1352⟩,⟨(R u44 Z2197 44),Z7040,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3323⟩,⟨⟨(R u65 Z440 65),Z4702,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1555 29),(R Z5502 u63 63),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2502 49),Z7284,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4847,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u44 Z1826 44),Z5633,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u124 Z2663 124),(R (R Z7648 u24 24) u88 88),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4362,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1143 u88 88),Z5259,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u39 Z2034 39),(R Z5862 u63 63),(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u124 Z2985 124)⟩,⟨⟨Z283,Z4535,Z283,Z283⟩,⟨Z1402,(R Z5417 u63 63),Z1402,Z1402⟩,⟨(R Z2240 u108 108),Z7099,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3395⟩,⟨⟨Z512,Z4777,Z512,Z512⟩,⟨Z1606,Z5530,Z1606,Z1606⟩,⟨(R u113 Z2521 113),(R (R Z7341 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3718⟩,⟨⟨Z931,Z4870,Z931,Z931⟩,⟨Z1850,Z5667,Z1850,Z1850⟩,⟨(R Z2731 u125 125),(R (R (R (R Z7677 u24 24) u64 64) u88 88) u128 128),(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z4032⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4418 u63 63),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1193,(R Z5284 u63 63),Z1193,Z1193⟩,⟨(R u120 Z2076 120),Z6848,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u124 Z3034 124)⟩,⟨⟨(R u39 Z318 39),Z4584,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u29 Z1469 29),(R Z5442 u63 63),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),Z7174,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3464⟩,⟨⟨Z564,Z4802,Z564,Z564⟩,⟨Z1735,Z5553,Z1735,Z1735⟩,⟨(R u113 Z2554 113),Z7495,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3761⟩,⟨⟨Z983,Z5195,Z983,Z983⟩,⟨(R u109 Z1905 109),Z5712,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2775 120),Z7784,(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z4207⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4258,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5221 u63 63),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1961,Z5759,Z1961,Z1961⟩,(R u120 Z2872 120)⟩,⟨⟨(R u76 Z178 76),Z4470,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u28 Z1310 28),Z5338,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨Z2171,(R (R Z6959 u24 24) u88 88),Z2171,Z2171⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4667,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5474,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2420 109),Z7248,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3582⟩,⟨⟨(R Z776 u77 77),Z4828,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1800,Z5602,Z1800,Z1800⟩,⟨(R u113 Z2614 113),(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4314,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,Z5241,Z1095,Z1095⟩,⟨(R u39 Z1984 39),Z5805,(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2953⟩,⟨⟨Z247,Z4516,Z247,Z247⟩,⟨(R Z1356 u92 92),Z5375,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2215,Z7048,Z2215,Z2215⟩,Z3327⟩,⟨⟨Z459,(R Z4707 u63 63),Z459,Z459⟩,⟨(R u29 Z1567 29),Z5511,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2508 113),Z7314,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3647⟩,⟨⟨Z883,Z4852,Z883,Z883⟩,⟨Z1830,Z5641,Z1830,Z1830⟩,⟨(R u124 Z2668 124),(R (R Z7654 u24 24) u88 88),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z4005⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4369,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1147 u88 88),Z5266,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2041,(R (R Z6736 u24 24) u88 88),Z2041,Z2041⟩,Z2989⟩,⟨⟨Z292,Z4548,Z292,Z292⟩,⟨(R Z1407 u92 92),Z5422,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u44 Z2253 44),(R (R Z7108 u24 24) u88 88),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3422⟩,⟨⟨(R u76 Z541 76),(R Z4783 u63 63),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5535,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),Z7357,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3729⟩,⟨⟨Z936,Z4883,Z936,Z936⟩,⟨Z1857,(R Z5679 u63 63),Z1857,Z1857⟩,⟨Z2754,Z7733,Z2754,Z2754⟩,(R Z4046 u63 63)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4427,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1198 u88 88),(R Z5297 u63 63),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2107,(R (R Z6862 u64 64) u128 128),Z2107,Z2107⟩,Z3043⟩,⟨⟨Z334,Z4596,Z334,Z334⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5449,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2357 109),Z7180,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3493⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4807,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1750,Z5566,Z1750,Z1750⟩,⟨(R u113 Z2558 113),(R (R Z7504 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3773⟩,⟨⟨Z988,Z5199,Z988,Z988⟩,⟨Z1924,Z5719,Z1924,Z1924⟩,⟨Z2779,(R (R Z7817 u64 64) u128 128),Z2779,Z2779⟩,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4270,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5225,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1967,(R Z5773 u63 63),Z1967,Z1967⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨(R u76 Z185 76),Z4486,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u28 Z1323 28),Z5345,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R Z2183 u108 108),(R (R Z6976 u24 24) u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z386,(R Z4672 u63 63),Z386,Z386⟩,⟨(R u93 Z1528 93),(R Z5480 u63 63),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2435,Z7259,Z2435,Z2435⟩,Z3594⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4833,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R Z1814 u103 103),Z5608,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2628,Z7602,Z2628,Z2628⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4328,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1117 u24 24),Z5248,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u39 Z1999 39),(R Z5816 u63 63),(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u124 Z2973 124)⟩,⟨⟨(R u14 Z261 14),Z4526,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u28 Z1362 28),Z5385,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨Z2232,Z7085,Z2232,Z2232⟩,Z3335⟩,⟨⟨(R Z483 u12 12),(R Z4732 u63 63),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1583 93),Z5516,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2512 113),Z7324,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3677⟩,⟨⟨Z920,(R Z4858 u63 63),Z920,Z920⟩,⟨Z1834,(R Z5652 u63 63),Z1834,Z1834⟩,⟨(R u124 Z2674 124),(R (R (R (R Z7659 u24 24) u64 64) u88 88) u128 128),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z4011⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4380,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1170 u24 24),Z5271,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2067,(R (R Z6819 u24 24) u88 88),Z2067,Z2067⟩,Z2999⟩,⟨⟨(R Z298 u78 78),Z4555,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1411 u92 92),Z5429,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R (R u44 (R Z2268 u12 12) 44) u60 60),(R (R Z7113 u24 24) u88 88),(R (R u44 (R Z2268 u12 12) 44) u60 60),(R (R u44 (R Z2268 u12 12) 44) u60 60)⟩,Z3452⟩,⟨⟨(R u76 Z545 76),Z4787,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5541 u63 63),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2530 49),Z7365,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3735⟩,⟨⟨Z967,Z4889,Z967,Z967⟩,⟨(R Z1866 u108 108),Z5693,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 Z2764 120),Z7745,(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z4191⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4435,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1255 29),Z5305,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),(R (R Z6889 u24 24) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩,⟨⟨(R Z348 u103 103),Z4602,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1489 93),Z5455,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),Z7210,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3503⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4813,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨Z1755,Z5572,Z1755,Z1755⟩,⟨(R u49 Z2578 49),(R (R Z7530 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3799⟩,⟨⟨Z993,Z5206,Z993,Z993⟩,⟨Z1940,Z5732,Z1940,Z1940⟩,(R u39 Z2803 39),Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4287,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1065,Z5230,Z1065,Z1065⟩,⟨Z1972,Z5781,Z1972,Z1972⟩,(R u49 Z2895 49)⟩,⟨⟨(R u1 Z195 1),Z4494,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1342,Z5354,Z1342,Z1342⟩,⟨Z2187,(R (R Z7000 u64 64) u128 128),Z2187,Z2187⟩,(R Z3263 u125 125)⟩,⟨⟨(R u80 Z397 80),Z4687,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u93 Z1535 93),Z5494,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z7269,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3615⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4840,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u44 Z1820 44),Z5619,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z7643 u24 24) u88 88),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,Z3984⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4344,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1138,Z5253,Z1138,Z1138⟩,⟨(R u39 Z2003 39),(R Z5846 u63 63),(R u39 Z2003 39),(R u39 Z2003 39)⟩,Z2979⟩,⟨⟨(R u14 Z267 14),Z4531,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u28 Z1370 28),Z5398,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R Z2236 u108 108),Z7093,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3359⟩,⟨⟨(R u76 Z499 76),Z4771,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1593 93),Z5523,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2516 113),(R (R Z7337 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3688⟩,⟨⟨Z924,Z4863,Z924,Z924⟩,⟨(R u44 Z1838 44),Z5657,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2713 113),(R (R Z7664 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4023⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4403,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1186,Z5278,Z1186,Z1186⟩,⟨(R u120 Z2072 120),(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u124 Z3030 124)⟩,⟨⟨(R u39 Z309 39),Z4568,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u28 Z1424 28),Z5434,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u109 Z2313 109),Z7139,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3458⟩,⟨⟨Z550,Z4797,Z550,Z550⟩,⟨Z1712,Z5546,Z1712,Z1712⟩,⟨(R u113 Z2550 113),Z7383,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3741⟩,⟨⟨Z971,(R Z4897 u63 63),Z971,Z971⟩,⟨(R Z1870 u108 108),(R Z5707 u63 63),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 Z2771 120),Z7770,(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z4200⟩⟩,⟨⟨⟨Z147,Z4450,Z147,Z147⟩,⟨(R u93 Z1286 93),Z5318,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,Z6911,Z2136,Z2136⟩,(R (R u124 (R (R Z3103 u92 92) u108 108) 124) u128 128)⟩,⟨⟨(R Z352 u103 103),Z4615,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1500,Z5462,Z1500,Z1500⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7221,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3528⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4817,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1761,(R Z5580 u63 63),Z1761,Z1761⟩,⟨(R u49 Z2588 49),Z7552,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3818⟩,⟨⟨(R u28 Z1003 28),Z5210,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R Z1948 u46 46),Z5738,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u120 Z2818 120),Z4235⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4252 u63 63),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1019,Z5216,Z1019,Z1019⟩,⟨Z1956,(R Z5752 u63 63),Z1956,Z1956⟩,(R Z2839 u103 103)⟩,⟨⟨(R u76 Z172 76),(R Z4466 u63 63),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1304,Z5333,Z1304,Z1304⟩,⟨(R u44 Z2152 44),Z6949,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨Z366,Z4652,Z366,Z366⟩,⟨(R u29 Z1505 29),Z5468,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2409 109),(R (R Z7232 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3542⟩,⟨⟨(R u80 Z757 80),(R Z4825 u63 63),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u39 Z1784 39),Z5598,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u113 Z2605 113),(R (R Z7572 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4296,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1083 93),Z5237,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1980 39),Z5800,(R u39 Z1980 39),(R u39 Z1980 39)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z232 65),(R Z4510 u63 63),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1353,Z5368,Z1353,Z1353⟩,⟨(R u44 Z2198 44),(R (R Z7041 u24 24) u88 88),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3324⟩,⟨⟨(R u65 Z446 65),Z4703,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1556 29),(R Z5508 u63 63),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2505 49),(R (R Z7308 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4848 u63 63),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u44 Z1827 44),Z5636,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R Z7650 u24 24) u88 88),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,Z3995⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4366 u63 63),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1144 u88 88),Z5261,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z2035 39),(R Z5868 u63 63),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u124 Z2986 124)⟩,⟨⟨Z285,Z4536,Z285,Z285⟩,⟨Z1403,Z5418,Z1403,Z1403⟩,⟨(R u44 Z2243 44),Z7101,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3413⟩,⟨⟨Z531,Z4778,Z531,Z531⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5531 u63 63),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2522,(R (R (R (R Z7342 u24 24) u64 64) u88 88) u128 128),Z2522,Z2522⟩,Z3719⟩,⟨⟨Z932,Z4871,Z932,Z932⟩,⟨Z1851,(R Z5671 u63 63),Z1851,Z1851⟩,⟨Z2734,(R (R (R (R Z7681 u24 24) u64 64) u88 88) u128 128),Z2734,Z2734⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4419 u63 63),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1195 u88 88),Z5292,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2078 u103 103),Z6850,(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R u124 Z3035 124)⟩,⟨⟨(R u39 Z320 39),(R Z4587 u63 63),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u29 Z1470 29),Z5443,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2322 109),Z7175,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3465⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4803,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1736,Z5554,Z1736,Z1736⟩,⟨(R u113 Z2555 113),Z7498,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3762⟩,⟨⟨Z984,Z5196,Z984,Z984⟩,⟨(R u109 Z1906 109),Z5715,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2776 120),(R (R Z7786 u64 64) u128 128),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z4210⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4260,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5222,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1962,(R Z5760 u63 63),Z1962,Z1962⟩,(R u120 Z2878 120)⟩,⟨⟨(R u76 Z181 76),Z4471,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1317,(R Z5339 u63 63),Z1317,Z1317⟩,⟨Z2179,(R (R Z6972 u24 24) u88 88),Z2179,Z2179⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4669 u63 63),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1509 29),Z5475,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2421 109),Z7249,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3585⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4829,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1801,Z5603,Z1801,Z1801⟩,⟨(R u113 Z2615 113),Z7592,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4318,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1105,Z5242,Z1105,Z1105⟩,⟨(R u39 Z1987 39),(R Z5806 u63 63),(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2964⟩,⟨⟨(R u14 Z249 14),Z4518,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1357 u92 92),Z5376,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2229,Z7054,Z2229,Z2229⟩,Z3328⟩,⟨⟨(R u14 Z465 14),(R Z4708 u63 63),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1580 93),Z5512,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2509 113),Z7318,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3671⟩,⟨⟨Z894,Z4853,Z894,Z894⟩,⟨Z1831,(R Z5642 u63 63),Z1831,Z1831⟩,⟨(R u124 (R u120 Z2671 120) 124),(R (R Z7655 u24 24) u88 88),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4375,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1148,(R Z5267 u63 63),Z1148,Z1148⟩,⟨Z2043,(R (R Z6794 u24 24) u88 88),Z2043,Z2043⟩,Z2990⟩,⟨⟨(R Z294 u78 78),(R Z4550 u63 63),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1408 u92 92),Z5424,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R u44 Z2263 44) u60 60),(R (R Z7109 u24 24) u88 88),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,Z3427⟩,⟨⟨(R u76 Z542 76),Z4784,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5536,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),(R (R Z7361 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3730⟩,⟨⟨Z941,Z4884,Z941,Z941⟩,⟨Z1860,Z5688,Z1860,Z1860⟩,⟨(R Z2757 u56 56),Z7735,(R Z2757 u56 56),(R Z2757 u56 56)⟩,(R Z4047 u63 63)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4428,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1199 u88 88),Z5298,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2110 109),(R (R Z6873 u64 64) u128 128),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3044⟩,⟨⟨Z340,Z4597,Z340,Z340⟩,⟨(R u93 Z1484 93),Z5452,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2358 109),Z7182,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3495⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4808,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1751,Z5567,Z1751,Z1751⟩,⟨Z2574,(R (R Z7506 u24 24) u88 88),Z2574,Z2574⟩,Z3793⟩,⟨⟨Z989,Z5201,Z989,Z989⟩,⟨Z1931,Z5720,Z1931,Z1931⟩,Z2780,Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4274,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5226,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1968,Z5774,Z1968,Z1968⟩,(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩,⟨⟨Z186,Z4487,Z186,Z186⟩,⟨Z1327,Z5347,Z1327,Z1327⟩,⟨(R Z2184 u108 108),(R (R Z6977 u24 24) u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u80 Z388 80),Z4675,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u93 Z1530 93),Z5489,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z7264 u64 64) u128 128),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3595⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4836,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1815,Z5612,Z1815,Z1815⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7604 u64 64) u128 128),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4332,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1118 u24 24),Z5249,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u39 Z2000 39),Z5838,(R u39 Z2000 39),(R u39 Z2000 39)⟩,(R u124 Z2975 124)⟩,⟨⟨(R u14 Z262 14),Z4527,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u28 Z1367 28),Z5388,(R u28 Z1367 28),(R u28 Z1367 28)⟩,⟨Z2233,Z7086,Z2233,Z2233⟩,Z3337⟩,⟨⟨(R u76 Z488 76),Z4768,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1590 93),Z5519,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2513 113),(R (R Z7333 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3680⟩,⟨⟨Z921,Z4859,Z921,Z921⟩,⟨(R u44 Z1835 44),Z5653,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2682 49),(R (R Z7661 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4012⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4387,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1171 u24 24),Z5272,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u120 Z2068 120),(R (R Z6820 u24 24) u88 88),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u124 Z3026 124)⟩,⟨⟨(R Z299 u78 78),Z4556,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u28 Z1414 28),(R Z5430 u63 63),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u45 Z2303 45),(R (R Z7116 u24 24) u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3454⟩,⟨⟨(R u76 Z546 76),Z4789,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5542,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2531 49),Z7367,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3737⟩,⟨⟨Z968,Z4892,Z968,Z968⟩,⟨Z1867,Z5696,Z1867,Z1867⟩,⟨Z2768,(R (R Z7747 u64 64) u128 128),Z2768,Z2768⟩,Z4192⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4443,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1266 29),(R Z5306 u63 63),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2122 109),(R (R Z6900 u64 64) u128 128),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩,⟨⟨(R Z349 u103 103),Z4603,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1490 93),Z5457,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2381 u78 78),(R (R Z7215 u24 24) u88 88),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3506⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z4814,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨Z1756,Z5575,Z1756,Z1756⟩,⟨(R u49 Z2579 49),Z7533,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3800⟩,⟨⟨(R u28 Z997 28),(R Z5207 u63 63),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1943,Z5733,Z1943,Z1943⟩,(R (R Z2809 u56 56) u63 63),Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4288,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1070 93),Z5233,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1973,(R Z5782 u63 63),Z1973,Z1973⟩,(R u113 Z2921 113)⟩,⟨⟨(R u1 Z200 1),Z4495,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1343,Z5358,Z1343,Z1343⟩,⟨(R Z2188 u108 108),Z7001,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3317⟩,⟨⟨(R Z402 u88 88),(R Z4690 u63 63),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1552 u78 78),Z5497,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2490 49),(R (R Z7271 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3617⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4842,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1821,Z5620,Z1821,Z1821⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z7644 u24 24) u88 88),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,Z3986⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4350,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1139,Z5256,Z1139,Z1139⟩,⟨Z2030,(R Z5852 u63 63),Z2030,Z2030⟩,Z2982⟩,⟨⟨Z270,Z4532,Z270,Z270⟩,⟨Z1374,(R Z5402 u63 63),Z1374,Z1374⟩,⟨(R Z2237 u108 108),(R (R Z7095 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3361⟩,⟨⟨(R u76 Z500 76),Z4773,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1594 93),Z5525,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2517 113),(R (R Z7338 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3704⟩,⟨⟨Z926,Z4866,Z926,Z926⟩,⟨Z1845,Z5658,Z1845,Z1845⟩,⟨(R u113 Z2714 113),(R (R Z7665 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4024⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4404,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1187,Z5279,Z1187,Z1187⟩,⟨(R u120 Z2073 120),Z6839,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u124 Z3031 124)⟩,⟨⟨(R u39 Z310 39),Z4569,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R (R u28 (R Z1437 u12 12) 28) u60 60),Z5436,(R (R u28 (R Z1437 u12 12) 28) u60 60),(R (R u28 (R Z1437 u12 12) 28) u60 60)⟩,⟨(R u109 Z2314 109),Z7141,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3460⟩,⟨⟨Z551,(R Z4798 u63 63),Z551,Z551⟩,⟨Z1723,Z5549,Z1723,Z1723⟩,⟨(R u113 Z2551 113),Z7385,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3756⟩,⟨⟨Z979,(R Z4903 u63 63),Z979,Z979⟩,⟨Z1871,Z5708,Z1871,Z1871⟩,⟨(R u120 Z2772 120),Z7772,(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z4202⟩⟩,⟨⟨⟨Z148,Z4451,Z148,Z148⟩,⟨(R u93 Z1287 93),Z5322,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2145,Z6912,Z2145,Z2145⟩,(R (R u124 (R (R Z3104 u92 92) u108 108) 124) u128 128)⟩,⟨⟨Z353,(R Z4618 u63 63),Z353,Z353⟩,⟨(R u29 Z1501 29),(R Z5463 u63 63),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2386 45),Z7222,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3531⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4819,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1762,(R Z5586 u63 63),Z1762,Z1762⟩,⟨(R u49 Z2591 49),Z7554,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3823⟩,⟨⟨(R u28 Z1004 28),Z5211,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R Z1949 u46 46),Z5741,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u120 Z2820 120),Z4246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4254,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1025,Z5217,Z1025,Z1025⟩,⟨Z1957,Z5754,Z1957,Z1957⟩,(R u120 Z2867 120)⟩,⟨⟨(R u76 Z175 76),(R Z4467 u63 63),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1307,Z5334,Z1307,Z1307⟩,⟨Z2156,Z6956,Z2156,Z2156⟩,Z3202⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4655,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5471,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2411 109),(R (R Z7235 u24 24) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3543⟩,⟨⟨(R u80 Z758 80),Z4826,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1789,Z5599,Z1789,Z1789⟩,⟨(R u113 Z2612 113),(R (R Z7574 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4306,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1088 93),Z5238,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u39 Z1981 39),(R Z5801 u63 63),(R u39 Z1981 39),(R u39 Z1981 39)⟩,(R Z2942 u125 125)⟩,⟨⟨(R u65 Z233 65),(R Z4511 u63 63),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1354 u92 92),(R Z5372 u63 63),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u44 Z2199 44),Z7044,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3325⟩,⟨⟨(R u65 Z447 65),Z4704,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1564 29),Z5509,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2506 113),Z7310,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3633⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4849,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1828,(R Z5637 u63 63),Z1828,Z1828⟩,⟨(R u120 Z2666 120),(R (R (R (R Z7651 u24 24) u64 64) u88 88) u128 128),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4367 u63 63),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1145 u88 88),Z5262,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z2037 39),Z6714,(R u39 Z2037 39),(R u39 Z2037 39)⟩,(R u124 Z2987 124)⟩,⟨⟨Z286,Z4546,Z286,Z286⟩,⟨Z1404,Z5419,Z1404,Z1404⟩,⟨(R u44 Z2244 44),Z7103,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3417⟩,⟨⟨(R Z536 u12 12),Z4779,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u128 128),Z5532,(R (R (R Z1654 u88 88) u92 92) u128 128),(R (R (R Z1654 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2523 49),Z7353,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3725⟩,⟨⟨Z933,Z4874,Z933,Z933⟩,⟨Z1854,Z5673,Z1854,Z1854⟩,⟨Z2742,(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),Z2742,Z2742⟩,Z4043⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4422,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1196 u88 88),Z5293,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2083,(R (R Z6855 u64 64) u128 128),Z2083,Z2083⟩,Z3038⟩,⟨⟨Z329,(R Z4588 u63 63),Z329,Z329⟩,⟨(R u29 Z1474 29),Z5444,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7176 u24 24) u88 88),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3467⟩,⟨⟨(R u76 Z593 76),Z4804,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1737,Z5557,Z1737,Z1737⟩,⟨(R u113 Z2556 113),(R (R Z7502 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3763⟩,⟨⟨Z985,Z5197,Z985,Z985⟩,⟨(R u109 Z1917 109),(R Z5716 u63 63),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2777,Z7804,Z2777,Z2777⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4262,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1038 u88 88),Z5223,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1963,Z5769,Z1963,Z1963⟩,(R (R u120 Z2887 120) u128 128)⟩,⟨⟨(R u76 Z182 76),Z4472,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u28 Z1321 28),Z5341,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2180,(R (R Z6973 u24 24) u88 88),Z2180,Z2180⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4670 u63 63),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5476,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2424 109),Z7251,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3589⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4831,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R Z1812 u103 103),Z5606,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2616 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4322,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,Z5245,Z1114,Z1114⟩,⟨(R u39 Z1996 39),Z5809,(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2965⟩,⟨⟨(R u14 Z256 14),Z4519,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R Z1359 u92 92),Z5377,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2230,(R (R Z7056 u24 24) u88 88),Z2230,Z2230⟩,Z3331⟩,⟨⟨(R u14 Z476 14),(R Z4730 u63 63),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1581 93),Z5514,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2510 113),(R (R Z7320 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3672⟩,⟨⟨Z906,Z4854,Z906,Z906⟩,⟨(R u44 Z1832 44),Z5645,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u124 (R u120 Z2672 120) 124),(R (R Z7656 u24 24) u88 88),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩,Z4007⟩⟩,⟨⟨⟨Z87,Z4378,Z87,Z87⟩,⟨Z1167,Z5268,Z1167,Z1167⟩,⟨Z2045,(R (R Z6806 u24 24) u88 88),Z2045,Z2045⟩,Z2991⟩,⟨⟨(R Z295 u78 78),(R Z4551 u63 63),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1409 u92 92),Z5425,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R Z7110 u24 24) u88 88),(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R u44 (R Z2266 u12 12) 44) u60 60)⟩,Z3430⟩,⟨⟨(R u76 Z543 76),Z4785,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5537,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2527 49),Z7362,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3732⟩,⟨⟨Z953,Z4887,Z953,Z953⟩,⟨Z1863,Z5691,Z1863,Z1863⟩,⟨(R u120 Z2762 120),(R (R Z7740 u64 64) u128 128),(R u120 Z2762 120),(R u120 Z2762 120)⟩,(R Z4048 u63 63)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4432,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1200,Z5301,Z1200,Z1200⟩,⟨(R u109 Z2115 109),Z6884,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3051⟩,⟨⟨Z343,Z4599,Z343,Z343⟩,⟨(R u93 Z1485 93),(R Z5453 u63 63),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2360 109),Z7183,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3496⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4811,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨Z1752,Z5570,Z1752,Z1752⟩,⟨(R u49 Z2576 49),(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3794⟩,⟨⟨(R u28 Z991 28),Z5202,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1936,Z5723,Z1936,Z1936⟩,Z2785,Z4219⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4278,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1042,Z5228,Z1042,Z1042⟩,⟨Z1969,Z5777,Z1969,Z1969⟩,(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩,⟨⟨(R u76 Z187 76),Z4488,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1332,(R Z5351 u63 63),Z1332,Z1332⟩,⟨(R Z2185 u108 108),(R (R Z6980 u24 24) u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u80 Z390 80),Z4676,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 Z1531 93),Z5492,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2470 80),Z7266,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3613⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4837 u63 63),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R Z1817 u103 103),(R Z5616 u63 63),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2651 u56 56),Z7606,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3982⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4334,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1119 u24 24),Z5251,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u39 Z2001 39),Z5841,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u124 Z2976 124)⟩,⟨⟨Z263,Z4528,Z263,Z263⟩,⟨(R u28 Z1368 28),(R Z5389 u63 63),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨Z2234,Z7089,Z2234,Z2234⟩,Z3339⟩,⟨⟨(R u76 Z489 76),Z4769,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1591 93),(R Z5520 u63 63),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2514 113),(R (R Z7334 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3682⟩,⟨⟨Z922,Z4861,Z922,Z922⟩,⟨(R u44 Z1836 44),Z5654,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2688 49),(R (R Z7662 u24 24) u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z4015⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4395,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1172 u24 24),Z5275,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2069,(R (R Z6821 u24 24) u88 88),Z2069,Z2069⟩,(R u124 Z3028 124)⟩,⟨⟨Z300,Z4563,Z300,Z300⟩,⟨(R u28 Z1415 28),Z5432,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u45 Z2306 45),(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3455⟩,⟨⟨(R u76 Z547 76),Z4790,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5544,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z7369 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3738⟩,⟨⟨Z969,(R Z4893 u63 63),Z969,Z969⟩,⟨(R Z1868 u108 108),Z5700,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2769,(R (R Z7758 u64 64) u128 128),Z2769,Z2769⟩,Z4194⟩⟩,⟨⟨⟨Z139,Z4444,Z139,Z139⟩,⟨(R u29 Z1267 29),(R Z5312 u63 63),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2128 109),Z6903,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R u124 (R (R Z3101 u92 92) u108 108) 124) u128 128)⟩,⟨⟨(R Z350 u103 103),Z4604,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1493 93),Z5458,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,Z7218,Z2382,Z2382⟩,Z3525⟩,⟨⟨Z724,Z4815,Z724,Z724⟩,⟨Z1759,(R Z5576 u63 63),Z1759,Z1759⟩,⟨(R u49 Z2586 49),Z7537,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3811⟩,⟨⟨(R u28 Z998 28),Z5208,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R Z1945 u46 46),Z5736,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u120 Z2815 120),Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4290,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1076 93),(R Z5234 u63 63),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1974,(R Z5788 u63 63),Z1974,Z1974⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z218 u13 13),Z4496,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1350,Z5361,Z1350,Z1350⟩,⟨Z2189,(R (R Z7015 u64 64) u128 128),Z2189,Z2189⟩,Z3318⟩,⟨⟨(R u1 Z408 1),(R Z4691 u63 63),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1553,(R Z5498 u63 63),Z1553,Z1553⟩,⟨(R u49 Z2493 49),Z7278,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3618⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4843,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1822,Z5623,Z1822,Z1822⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R Z7646 u24 24) u88 88),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4351,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1140,(R Z5257 u63 63),Z1140,Z1140⟩,⟨(R u39 Z2031 39),Z5855,(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u124 Z2983 124)⟩,⟨⟨Z276,Z4533,Z276,Z276⟩,⟨Z1380,Z5410,Z1380,Z1380⟩,⟨(R Z2238 u108 108),Z7097,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3372⟩,⟨⟨(R u76 Z501 76),Z4774,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1595 93),Z5526,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2518 113),(R (R Z7339 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3706⟩,⟨⟨Z927,(R Z4867 u63 63),Z927,Z927⟩,⟨Z1847,(R Z5662 u63 63),Z1847,Z1847⟩,⟨(R u113 Z2719 113),(R (R (R (R Z7666 u24 24) u64 64) u88 88) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4025⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4414,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1190,Z5280,Z1190,Z1190⟩,⟨Z2074,Z6842,Z2074,Z2074⟩,(R u124 Z3032 124)⟩,⟨⟨Z314,Z4572,Z314,Z314⟩,⟨(R (R u28 (R Z1438 u12 12) 28) u60 60),Z5438,(R (R u28 (R Z1438 u12 12) 28) u60 60),(R (R u28 (R Z1438 u12 12) 28) u60 60)⟩,⟨(R u109 Z2315 109),Z7146,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3462⟩,⟨⟨Z555,Z4799,Z555,Z555⟩,⟨Z1733,(R Z5550 u63 63),Z1733,Z1733⟩,⟨(R u113 Z2552 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3758⟩,⟨⟨Z980,Z5193,Z980,Z980⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5710,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u120 Z2773 120),(R (R Z7775 u64 64) u128 128),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z4203⟩⟩,⟨⟨⟨Z160,Z4452,Z160,Z160⟩,⟨(R u93 Z1292 93),Z5325,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2146,(R (R Z6920 u24 24) u88 88),Z2146,Z2146⟩,Z3158⟩,⟨⟨Z354,(R Z4619 u63 63),Z354,Z354⟩,⟨(R u29 Z1502 29),Z5464,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7228 u24 24) u88 88),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3536⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4820,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1763,Z5587,Z1763,Z1763⟩,⟨(R u113 Z2602 113),(R (R Z7568 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3830⟩,⟨⟨Z1005,Z5212,Z1005,Z1005⟩,⟨Z1951,(R Z5742 u63 63),Z1951,Z1951⟩,(R u120 Z2822 120),Z4247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4256,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1031,Z5220,Z1031,Z1031⟩,⟨Z1960,Z5756,Z1960,Z1960⟩,(R u120 Z2869 120)⟩,⟨⟨(R u76 Z176 76),(R Z4468 u63 63),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u28 Z1309 28),Z5335,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2170,(R (R Z6958 u64 64) u128 128),Z2170,Z2170⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R Z375 u16 16),Z4656,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1507 29),(R Z5472 u63 63),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2412 109),(R (R (R (R Z7237 u24 24) u64 64) u88 88) u128 128),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3566⟩,⟨⟨(R u80 Z759 80),Z4827,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1799,Z5601,Z1799,Z1799⟩,⟨(R u113 Z2613 113),(R (R Z7576 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4310 u63 63),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1091,Z5240,Z1091,Z1091⟩,⟨(R u39 Z1983 39),Z5802,(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2946⟩,⟨⟨(R Z244 u77 77),Z4515,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1355 u92 92),Z5373,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2204,Z7047,Z2204,Z2204⟩,Z3326⟩,⟨⟨(R Z455 u77 77),(R Z4706 u63 63),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1565 29),Z5510,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2507 113),Z7311,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3641⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4850,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u44 Z1829 44),Z5638,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u120 Z2667 120),(R (R Z7652 u24 24) u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4368 u63 63),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1146,Z5263,Z1146,Z1146⟩,⟨(R u39 Z2039 39),(R (R Z6719 u24 24) u88 88),(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u124 Z2988 124)⟩,⟨⟨Z289,Z4547,Z289,Z289⟩,⟨Z1406,Z5420,Z1406,Z1406⟩,⟨(R u44 Z2247 44),(R (R Z7106 u64 64) u128 128),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3418⟩,⟨⟨(R u76 Z539 76),Z4782,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1659,Z5533,Z1659,Z1659⟩,⟨(R u49 Z2524 49),Z7356,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3726⟩,⟨⟨Z934,(R Z4875 u63 63),Z934,Z934⟩,⟨Z1856,Z5675,Z1856,Z1856⟩,⟨Z2752,(R (R (R (R Z7687 u24 24) u64 64) u88 88) u128 128),Z2752,Z2752⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4426,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1197 u88 88),Z5296,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2084 45),Z6857,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3041⟩,⟨⟨Z332,Z4595,Z332,Z332⟩,⟨(R u29 Z1477 29),Z5447,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2356 109),Z7179,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3489⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4806,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1749,(R Z5558 u63 63),Z1749,Z1749⟩,⟨(R u113 Z2557 113),(R (R Z7503 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3764⟩,⟨⟨Z986,Z5198,Z986,Z986⟩,⟨(R Z1920 u103 103),Z5718,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2778,(R (R Z7807 u64 64) u128 128),Z2778,Z2778⟩,Z4214⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4266,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1039 u92 92),Z5224,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1965,Z5772,Z1965,Z1965⟩,(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩,⟨⟨(R u76 Z184 76),Z4479,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u28 Z1322 28),Z5343,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2182,(R (R Z6974 u24 24) u88 88),Z2182,Z2182⟩,(R Z3209 u125 125)⟩,⟨⟨(R u80 Z381 80),(R Z4671 u63 63),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1527 93),Z5479,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2433 u103 103),(R (R Z7256 u64 64) u128 128),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3591⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4832,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R Z1813 u103 103),(R Z5607 u63 63),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2617 113),Z7599,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4326,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1116 u24 24),(R Z5246 u63 63),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u39 Z1998 39),(R Z5810 u63 63),(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R Z2970 u60 60)⟩,⟨⟨(R u14 Z258 14),Z4520,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1360,(R Z5381 u63 63),Z1360,Z1360⟩,⟨Z2231,(R (R Z7083 u24 24) u88 88),Z2231,Z2231⟩,Z3333⟩,⟨⟨(R u14 Z478 14),(R Z4731 u63 63),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1582 93),Z5515,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2511 113),Z7323,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3675⟩,⟨⟨Z907,Z4857,Z907,Z907⟩,⟨(R u44 Z1833 44),(R Z5646 u63 63),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u120 Z2673 120),(R (R Z7658 u24 24) u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z4008⟩⟩,⟨⟨⟨Z88,Z4379,Z88,Z88⟩,⟨(R Z1169 u24 24),Z5270,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2048,(R (R Z6817 u64 64) u128 128),Z2048,Z2048⟩,Z2997⟩,⟨⟨(R Z297 u78 78),(R Z4552 u63 63),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1410 u92 92),Z5426,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R (R u44 (R Z2267 u12 12) 44) u60 60),(R (R Z7112 u24 24) u88 88),(R (R u44 (R Z2267 u12 12) 44) u60 60),(R (R u44 (R Z2267 u12 12) 44) u60 60)⟩,Z3451⟩,⟨⟨(R u76 Z544 76),Z4786,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5540,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),Z7364,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3733⟩,⟨⟨Z960,(R Z4888 u63 63),Z960,Z960⟩,⟨(R Z1865 u108 108),(R Z5692 u63 63),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u120 Z2763 120),Z7742,(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z4190⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4434,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1254,(R Z5302 u63 63),Z1254,Z1254⟩,⟨(R u109 Z2116 109),Z6887,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3080 124)⟩,⟨⟨Z347,Z4600,Z347,Z347⟩,⟨(R u93 Z1486 93),Z5454,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2361 109),Z7209,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3498⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R Z4812 u63 63),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨Z1753,(R Z5571 u63 63),Z1753,Z1753⟩,⟨(R u49 Z2577 49),Z7526,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3797⟩,⟨⟨Z992,Z5203,Z992,Z992⟩,⟨Z1937,(R Z5724 u63 63),Z1937,Z1937⟩,Z2787,Z4226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4286,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1044 29),Z5229,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1971,(R Z5778 u63 63),Z1971,Z1971⟩,(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩,⟨⟨Z190,Z4491,Z190,Z190⟩,⟨Z1341,Z5352,Z1341,Z1341⟩,⟨(R Z2186 u108 108),(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u80 Z394 80),Z4686,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1533 93),(R Z5493 u63 63),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2476 80),Z7267,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3614⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4839,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1818,Z5618,Z1818,Z1818⟩,⟨(R Z2652 u60 60),Z7620,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3983⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4335,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1121 u24 24),Z5252,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u39 Z2002 39),Z5845,(R u39 Z2002 39),(R u39 Z2002 39)⟩,Z2978⟩,⟨⟨Z266,Z4530,Z266,Z266⟩,⟨(R u28 Z1369 28),Z5397,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨Z2235,Z7091,Z2235,Z2235⟩,Z3341⟩,⟨⟨Z495,Z4770,Z495,Z495⟩,⟨(R u93 Z1592 93),Z5522,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2515 113),(R (R Z7335 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3684⟩,⟨⟨Z923,Z4862,Z923,Z923⟩,⟨Z1837,Z5656,Z1837,Z1837⟩,⟨(R u113 Z2708 113),(R (R Z7663 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4016⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4396,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1173 u24 24),(R Z5276 u63 63),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u120 Z2070 120),(R (R Z6823 u24 24) u88 88),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u124 Z3029 124)⟩,⟨⟨Z308,Z4564,Z308,Z308⟩,⟨(R u28 Z1418 28),Z5433,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),Z7137,(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,Z3456⟩,⟨⟨(R u76 Z548 76),Z4792,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5545,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z7376 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3739⟩,⟨⟨Z970,Z4896,Z970,Z970⟩,⟨(R Z1869 u108 108),(R Z5701 u63 63),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2770,Z7760,Z2770,Z2770⟩,Z4199⟩⟩,⟨⟨⟨Z141,Z4447,Z141,Z141⟩,⟨(R u93 Z1281 93),Z5316,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2133,(R (R Z6905 u24 24) u88 88),Z2133,Z2133⟩,(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩,⟨⟨(R Z351 u103 103),Z4614,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5459,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u45 Z2383 45),Z7219,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3527⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4816,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1760,Z5579,Z1760,Z1760⟩,⟨(R u49 Z2587 49),(R (R Z7538 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3817⟩,⟨⟨Z999,Z5209,Z999,Z999⟩,⟨(R Z1946 u46 46),(R Z5737 u63 63),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u120 Z2817 120),Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4294,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1077 93),Z5235,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1975,Z5796,Z1975,Z1975⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z221 65),Z4506,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1351,Z5366,Z1351,Z1351⟩,⟨(R u44 Z2193 44),Z7039,(R u44 Z2193 44),(R u44 Z2193 44)⟩,Z3320⟩,⟨⟨(R u1 Z420 1),(R Z4692 u63 63),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1554 29),Z5501,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2495 49),Z7280,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3619⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4844,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u44 Z1823 44),(R Z5624 u63 63),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u120 Z2660 120),(R (R Z7647 u24 24) u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3991⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4352,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1142 u88 88),Z5258,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z2032 39),(R Z5856 u63 63),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 Z2984 124)⟩,⟨⟨Z277,Z4534,Z277,Z277⟩,⟨Z1401,(R Z5411 u63 63),Z1401,Z1401⟩,⟨(R Z2239 u108 108),Z7098,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3393⟩,⟨⟨(R Z510 u78 78),Z4775,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1604,Z5527,Z1604,Z1604⟩,⟨(R u113 Z2519 113),(R (R Z7340 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3716⟩,⟨⟨Z930,Z4869,Z930,Z930⟩,⟨Z1848,Z5663,Z1848,Z1848⟩,⟨(R u113 Z2720 113),(R (R Z7674 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4027⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4415,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1191,Z5283,Z1191,Z1191⟩,⟨(R u120 Z2075 120),(R (R Z6847 u64 64) u128 128),(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u124 Z3033 124)⟩,⟨⟨Z317,Z4583,Z317,Z317⟩,⟨(R u29 Z1468 29),Z5441,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),(R (R Z7162 u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3463⟩,⟨⟨Z557,Z4800,Z557,Z557⟩,⟨Z1734,Z5552,Z1734,Z1734⟩,⟨(R u113 Z2553 113),Z7492,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3759⟩,⟨⟨Z981,Z5194,Z981,Z981⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5711,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u120 Z2774 120),Z7783,(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z4206⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4462,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1293 93),(R Z5326 u63 63),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2150 44),Z6924,(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z357,(R Z4620 u63 63),Z357,Z357⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5466,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2395 45),(R (R Z7229 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3538⟩,⟨⟨(R Z750 u13 13),Z4821,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1765,Z5591,Z1765,Z1765⟩,⟨(R u113 Z2603 113),(R (R Z7569 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3848⟩,⟨⟨(R u28 Z1009 28),Z5213,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1953,Z5745,Z1953,Z1953⟩,Z2828,(R Z4250 u63 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28529 ok28529)
