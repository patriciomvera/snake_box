import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s37915 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359007) (lf 9002839847275296391180) (lf 57349)) (node (lf 1279072875734794252) (lf 963864889196724268) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1564843) (lf 1135002771930857502) (lf 1564843) (lf 1564843)) (node (lf 6510338135) (lf 1130494775867523092) (lf 6510338135) (lf 6510338135))) (node (node (lf 7305658333200028598407) (lf 3408207) (lf 8560181044298291658772) (lf 7305658333200028598407)) (node (lf 101716168335525) (lf 138551552344142) (lf 101716168335525) (lf 101716168335525)) (node (lf 11953940565911115702338) (lf 100066833334326) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7449927751) (lf 891803996086911014) (lf 7449927751) (lf 7449927751))) (node (node (lf 25840603750407) (lf 3441023) (lf 8560181054193896308774) (lf 25840603750407)) (node (lf 91277957880799342247591950) (lf 7822203192758487072784) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12322920488879339945998) (lf 1008901981559586862) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 131407344877742) (lf 1107993270875504708) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 954862087250813060) (lf 107214061027358) (lf 1153056756886061112) (lf 954862087250813060)) (node (lf 9002857884217955877012) (lf 8264916047727113371672) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 1062934733338279944) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693418338862825528) (lf 8781280757807751200776) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 1204363) (lf 3391789) (lf 7969669057857863204878) (lf 1204363)) (node (lf 532497) (lf 107214061568046) (lf 532497) (lf 532497)) (node (lf 499765) (lf 100063074762782) (lf 499765) (lf 499765)) (node (lf 17248821471) (lf 1130534358286712852) (lf 17248821471) (lf 17248821471))) (node (node (lf 9731907717) (lf 3391835) (lf 140747555078166) (lf 9731907717)) (node (lf 1400875) (lf 6346364587667236257808) (lf 1400875) (lf 1400875)) (node (lf 1630405) (lf 123156577517664) (lf 1630405) (lf 1630405)) (node (lf 1908841) (lf 101165472088112) (lf 1908841) (lf 1908841))) (node (node (lf 1140973581) (lf 878300893047848976) (lf 1098986069003108400) (lf 1140973581)) (node (lf 62126769446959) (lf 819734304535265296) (lf 62126769446959) (lf 62126769446959)) (node (lf 16309182611) (lf 1008906378532208694) (lf 16309182611) (lf 16309182611)) (node (lf 13651122103080490516530) (lf 140750777180230) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 118209782161559) (lf 116553870237726) (lf 8781713137456840015942) (lf 118209782161559)) (node (lf 135802102669479) (lf 7896071238244798824472) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509781) (lf 747682759690207244) (lf 123709622509781) (lf 123709622509781)) (node (lf 9445872513899808129212) (lf 7969669054559328321544) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 9463472261) (lf 3359031) (lf 9076626824669780443150) (lf 9463472261)) (node (lf 10773348927598900822020) (lf 963870386754863158) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4228309039) (lf 123151745400862) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 1130522263792844822) (lf 1990891) (lf 1990891))) (node (node (lf 13624270987) (lf 3309929) (lf 9076870023447705403414) (lf 13624270987)) (node (lf 26941055082509) (lf 864770297587548176) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777801) (lf 8264961094718503436332) (lf 1777801) (lf 1777801)) (node (lf 1941613) (lf 135250333057072) (lf 1941613) (lf 1941613))) (node (node (lf 3422740499) (lf 107212048302096) (lf 1108015258624950320) (lf 3422740499)) (node (lf 16308936883) (lf 7896161305839299887120) (lf 16308936883) (lf 16308936883)) (node (lf 134704738771141) (lf 117655261069390) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664461525) (lf 1071984265065775208) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 48932092846103) (lf 107214062026798) (lf 9076897081329353392216) (lf 48932092846103)) (node (lf 3825655861) (lf 1134990677303492632) (lf 3825655861) (lf 3825655861)) (node (lf 1558297154291384394) (lf 1130534357749841932) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3195139) (lf 8781623031379431981064) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543626759) (lf 3227973) (lf 1153003977911222292) (lf 1543626759)) (node (lf 10847144912193109418018) (lf 112163272900684) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1153027620231151800) (lf 94569274916908) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906709733) (lf 972867689868099620) (lf 15906709733) (lf 15906709733))) (node (node (lf 95117487743109) (lf 3375481) (lf 8707691955289546227748) (lf 95117487743109)) (node (lf 1062952877763674252) (lf 1008898685172187152) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12249052438445024641036) (lf 819750794927980590) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1135037413930401964) (lf 1130537659237564472) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 46732801155093) (lf 954852741401444376) (lf 9002983986652628320312) (lf 46732801155093)) (node (lf 93091568025198314593337364) (lf 83568118448152) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426781003847) (lf 738675560167014408) (lf 65426781003847) (lf 65426781003847)) (node (lf 135805928259766) (lf 1130537662861443182) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 101715094446217) (lf 11275624560) (lf 1153056760375722092) (lf 101715094446217)) (node (lf 106115288604825) (lf 864785690750451742) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510321741) (lf 1130511268139532302) (lf 6510321741) (lf 6510321741)) (node (lf 3326217) (lf 9002677717688710758412) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548871) (lf 3244321) (lf 9002983962463372509196) (lf 548871)) (node (lf 253969) (lf 107213927350316) (lf 253969) (lf 253969)) (node (lf 1466523) (lf 98961281417246) (lf 1466523) (lf 1466523)) (node (lf 6376054863) (lf 1130504671472320532) (lf 6376054863) (lf 6376054863))) (node (node (lf 1188959098322862084) (lf 3375445) (lf 9003074038853966594068) (lf 1188959098322862084)) (node (lf 128105521160359) (lf 1135023665269669972) (lf 128105521160359) (lf 128105521160359)) (node (lf 14295867589) (lf 1008911880922333248) (lf 14295867589) (lf 14295867589)) (node (lf 6912794663) (lf 1044926383417786406) (lf 6912794663) (lf 6912794663))) (node (node (lf 81605370651179753903570950) (lf 734170311808974864) (lf 9076870032243798425638) (lf 81605370651179753903570950)) (node (lf 105015105872015) (lf 9297942718657935556624) (lf 105015105872015) (lf 105015105872015)) (node (lf 1679505) (lf 8265006135112823734324) (lf 1679505) (lf 1679505)) (node (lf 131407344877742) (lf 972886381565771846) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47832447000599) (lf 100060054863902) (lf 1153051260133146692) (lf 47832447000599)) (node (lf 31339772698647) (lf 7895990173451506008088) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 1098963530357309448) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056427) (lf 7305550239107557474312) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1597587) (lf 3408175) (lf 8781397854696597929998) (lf 1597587)) (node (lf 6510092305) (lf 98966985883700) (lf 6510092305) (lf 6510092305)) (node (lf 1024061) (lf 954868679756480542) (lf 1024061) (lf 1024061)) (node (lf 1153045214564942040) (lf 140747891441684) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 92919001391241) (lf 3318163) (lf 1153029266813255702) (lf 92919001391241)) (node (lf 7181033515) (lf 7526956208386795044880) (lf 7181033515) (lf 7181033515)) (node (lf 1908935) (lf 6715398563727063498796) (lf 1908935) (lf 1908935)) (node (lf 15638257833) (lf 108862053597232) (lf 15638257833) (lf 15638257833))) (node (node (lf 3288473615) (lf 864770297789153296) (lf 1107994367903711280) (lf 3288473615)) (node (lf 62125695672337) (lf 7822284257551779889168) (lf 62125695672337) (lf 62125695672337)) (node (lf 64327135158341) (lf 1008906379606097974) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880275) (lf 1062968269717995608) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026202252887867526) (lf 123156241842206) (lf 1153052359779008582) (lf 7896026202252887867526)) (node (lf 135801968418967) (lf 7896125281440327368728) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709622509721) (lf 828747552983023628) (lf 123709622509721) (lf 123709622509721)) (node (lf 210014640521278) (lf 738665108900970504) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 8560262105793049591822) (lf 10000375941)) (node (lf 125905692598437) (lf 100066497790006) (lf 125905692598437) (lf 125905692598437)) (node (lf 516143) (lf 1008922871206674462) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 1071941933532561430) (lf 1990819) (lf 1990819))) (node (node (lf 5167489035) (lf 3244397) (lf 747687701318516772) (lf 5167489035)) (node (lf 90671650296583557193433100) (lf 963849490866094096) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1663051) (lf 7822338316140471222316) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 882806692436803640) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013707411) (lf 89620398456856) (lf 1108019656671526960) (lf 12013707411)) (node (lf 1482805) (lf 8265105194513416765456) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 9298167936022699835476) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041812513980596) (lf 1108013062084804712) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 31337759285257) (lf 100066833752118) (lf 9076861061328427384936) (lf 31337759285257)) (node (lf 4362543157) (lf 100066832859166) (lf 4362543157) (lf 4362543157)) (node (lf 1810587) (lf 1130538755796418572) (lf 1810587) (lf 1810587)) (node (lf 3350935) (lf 9076861008551869251592) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764917767) (lf 3162439) (lf 1153011674492731412) (lf 4764917767)) (node (lf 100617059377319) (lf 112163273179212) (lf 100617059377319) (lf 100617059377319)) (node (lf 140750441906360) (lf 1135001675372658732) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443613413) (lf 1130533259848810532) (lf 16443613413) (lf 16443613413))) (node (node (lf 774698310208405636) (lf 3187075) (lf 8707836070477622345764) (lf 774698310208405636)) (node (lf 26941189349415) (lf 6641602564839673528336) (lf 26941189349415) (lf 26941189349415)) (node (lf 15906480325) (lf 864786791201767470) (lf 15906480325) (lf 15906480325)) (node (lf 62129856929839) (lf 891820488761327684) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 99516071190675) (lf 963877532842246168) (lf 8781695115361749106744) (lf 99516071190675)) (node (lf 134702322573461) (lf 83570400149528) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215151174) (lf 85221278351368) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1112522164304265398) (lf 140754334629998) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 828746454143238280) (lf 783720904101576748) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499763) (lf 963864884028997662) (lf 499763) (lf 499763)) (node (lf 8389369941) (lf 1044920335231418382) (lf 8389369941) (lf 8389369941)) (node (lf 3162383) (lf 6789140486433576091660) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 9003074034455920082956) (lf 1138821)) (node (lf 4362330137) (lf 878301994572759086) (lf 4362330137) (lf 4362330137)) (node (lf 2056347) (lf 98963563118622) (lf 2056347) (lf 2056347)) (node (lf 6375989279) (lf 1130512368053829652) (lf 6375989279) (lf 6375989279))) (node (node (lf 84122371432583) (lf 3359063) (lf 1153011674626949142) (lf 84122371432583)) (node (lf 128104447385737) (lf 123152819290179) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412670172895966150788) (lf 123156577386574) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257831) (lf 1071947981182058534) (lf 15638257831) (lf 15638257831))) (node (node (lf 783705509597364358) (lf 107212047630352) (lf 882806686598234160) (lf 783705509597364358)) (node (lf 1071961176664260774) (lf 7896017190651223769104) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728595) (lf 1135006070466002996) (lf 1728595) (lf 1728595)) (node (lf 62129722695729) (lf 1062958374113345606) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 30238650327047) (lf 107215269134366) (lf 8781623065464292442182) (lf 30238650327047)) (node (lf 65424633258023) (lf 8264952076524132401176) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287348821) (lf 140747891343368) (lf 53332287348821) (lf 53332287348821)) (node (lf 1711436585126035516) (lf 8781289765007005958152) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 1409359877) (lf 3211569) (lf 1071934784022118414) (lf 1409359877)) (node (lf 1351843) (lf 963877534721294388) (lf 1351843) (lf 1351843)) (node (lf 12685058221) (lf 1135012667535654942) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 1130494776001740822) (lf 1925349) (lf 1925349))) (node (node (lf 6198790635083801870468) (lf 3490145) (lf 8560262110191096102934) (lf 6198790635083801870468)) (node (lf 11745452171) (lf 8264825971336519286800) (lf 11745452171) (lf 11745452171)) (node (lf 15637995657) (lf 7527082324569524437036) (lf 15637995657) (lf 15637995657)) (node (lf 13355938164705535279146) (lf 127553751547952) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 3288473609) (lf 79170072240144) (lf 1098997064119550000) (lf 3288473609)) (node (lf 11216124835161333678096) (lf 9298023783451228373008) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48933972254741) (lf 105560633098304) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007157) (lf 1098997066737025112) (lf 2007157) (lf 2007157))) (node (node (lf 1677910037) (lf 7516741662) (lf 1153049062452035672) (lf 1677910037)) (node (lf 9076653869361651925158) (lf 1008889885857792024) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368537) (lf 891797947766325260) (lf 14564368537) (lf 14564368537)) (node (lf 17249042656) (lf 828737101985349640) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 13221666949) (lf 3522875) (lf 9003056021156922195982) (lf 13221666949)) (node (lf 99517413499013) (lf 105558351306816) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292335) (lf 117655261069342) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 1130538756467507222) (lf 7852597349) (lf 7852597349))) (node (node (lf 42334217707533) (lf 3285391) (lf 972867685371478052) (lf 42334217707533)) (node (lf 90673421238059478307602444) (lf 774711504548495376) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 99740291179273090748661770) (lf 9298077842039919706156) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104127639757) (lf 1130522266074546232) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14161436819) (lf 774708756306296856) (lf 7969885253729721565240) (lf 14161436819)) (node (lf 29140480991253) (lf 9298167898639304491024) (lf 29140480991253) (lf 29140480991253)) (node (lf 9002984002601856041108) (lf 698134917183275016) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023543) (lf 1071986464089030764) (lf 2023543) (lf 2023543))) (node (node (lf 5973155865) (lf 112163273637964) (lf 9076897090125446414440) (lf 5973155865)) (node (lf 101717107974313) (lf 116559507521566) (lf 101717107974313) (lf 101717107974313)) (node (lf 1826971) (lf 1130485979371716622) (lf 1826971) (lf 1826971)) (node (lf 3514795) (lf 5534662810227242549260) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208302727) (lf 3293511) (lf 1098959680723877908) (lf 11208302727)) (node (lf 127005875314855) (lf 117658683621454) (lf 127005875314855) (lf 127005875314855)) (node (lf 680003) (lf 954858789789138990) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 1130538757407031332) (lf 16443547813) (lf 16443547813))) (node (node (lf 918828891447050372) (lf 3416479) (lf 1153051257985663012) (lf 918828891447050372)) (node (lf 61026184060967) (lf 774698305979777040) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854107422429315212) (lf 963865983540903982) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584210991) (lf 1044942876092203076) (lf 7584210991) (lf 7584210991))) (node (node (lf 117108257235077) (lf 107212585173016) (lf 8781713129760258621496) (lf 117108257235077)) (node (lf 134702591025301) (lf 864783497632940056) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 882790748243132424) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986815065) (lf 140753998405750) (lf 7986815065) (lf 7986815065))) (node (node (lf 972878684850667656) (lf 819749701120606252) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 417835) (lf 810743593928343582) (lf 417835) (lf 417835)) (node (lf 1024093) (lf 1130534357884059662) (lf 1024093) (lf 1024093)) (node (lf 3277077) (lf 828739301008605196) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138823) (lf 3227943) (lf 1153052355886694412) (lf 1138823)) (node (lf 6510092319) (lf 954858789453594670) (lf 6510092319) (lf 6510092319)) (node (lf 4362575917) (lf 100060793061406) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 1130531059751780372) (lf 1843297) (lf 1843297))) (node (node (lf 10268778631) (lf 3178841) (lf 828744798566744086) (lf 10268778631)) (node (lf 1044928033423917192) (lf 138549404860528) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 98531217821735768159698950) (lf 1008922876038611028) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781959) (lf 1107976778201088038) (lf 16577781959) (lf 16577781959))) (node (node (lf 95667176464518) (lf 878296495001272336) (lf 1071957873766367280) (lf 95667176464518)) (node (lf 8781505959233624260750) (lf 7527091316375616405520) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309199059) (lf 9298167918430513791028) (lf 16309199059) (lf 16309199059)) (node (lf 1657386792662138928) (lf 1098987171132375110) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 100615582834835) (lf 10939383838) (lf 8707908146763358076998) (lf 100615582834835)) (node (lf 93696104703966975552176150) (lf 8264961083723387158552) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288981) (lf 1130484879725854732) (lf 6510288981) (lf 6510288981)) (node (lf 141304224719037) (lf 6789068426640514777096) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4630618117) (lf 3375413) (lf 7969822180245194080270) (lf 4630618117)) (node (lf 1351717) (lf 1135006073083625524) (lf 1351717) (lf 1351717)) (node (lf 4362592311) (lf 112157702848542) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 882790749182656534) (lf 1925351) (lf 1925351))) (node (node (lf 9597722763) (lf 3309923) (lf 9076843001849941131286) (lf 9597722763)) (node (lf 26941055131685) (lf 774698303697960976) (lf 26941055131685) (lf 26941055131685)) (node (lf 15638143173) (lf 810742498443296812) (lf 15638143173) (lf 15638143173)) (node (lf 16040943819) (lf 130852286480432) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731940489) (lf 1008913528579162128) (lf 1099005860212703280) (lf 9731940489)) (node (lf 3557187603) (lf 918813496337596432) (lf 3557187603) (lf 3557187603)) (node (lf 102762089264516544363790356) (lf 1008911877164236864) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852433461) (lf 140751985139800) (lf 7852433461) (lf 7852433461))) (node (node (lf 3825410071) (lf 138551552344094) (lf 1153051261475323992) (lf 3825410071)) (node (lf 9076653868811560468630) (lf 963853890657894424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761939) (lf 1044920335097200652) (lf 761939) (lf 761939)) (node (lf 17248813248) (lf 1098953083654111240) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 1006706695) (lf 3522881) (lf 9076870019049658892302) (lf 1006706695)) (node (lf 8412526037914533249156) (lf 105564055928896) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11806208975238779568176) (lf 138546787516446) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693605) (lf 828752501791981604) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000834017446539126980612) (lf 3482023) (lf 1098968476816900132) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 864783497096069136) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 1008900882047959084) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 1130533261190987832) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5704425491) (lf 819744752580083736) (lf 9002902921859335503928) (lf 5704425491)) (node (lf 64325255864341) (lf 783709901133430808) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106587207) (lf 698139315229851656) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986667575) (lf 1108015261108060268) (lf 7986667575) (lf 7986667575))) (node (node (lf 119307280507029) (lf 117660831776854) (lf 9076870070726705397868) (lf 119307280507029)) (node (lf 101717107875993) (lf 138549740404766) (lf 101717107875993) (lf 101717107875993)) (node (lf 2056395) (lf 85221681004558) (lf 2056395) (lf 2056395)) (node (lf 3211529) (lf 8559928838321111941132) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3391821) (lf 7969822183543728963604) (lf 13355835527)) (node (lf 8486322024707362447522) (lf 10939662414) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1728707) (lf 1008905283852566580) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 137999849750566) (lf 7449944167) (lf 7449944167))) (node (node (lf 43432789811215) (lf 3539325) (lf 1107976775717486630) (lf 43432789811215)) (node (lf 61026049810471) (lf 9297933711458680799248) (lf 61026049810471) (lf 61026049810471)) (node (lf 52232104501263) (lf 7896161322331974303790) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449927727) (lf 1071964473856475204) (lf 7449927727) (lf 7449927727))) (node (node (lf 954846693886673028) (lf 94568939094046) (lf 9076870042139403075640) (lf 954846693886673028)) (node (lf 6936804533563976614036) (lf 7084324427007554584600) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 972862740790706184) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852597305) (lf 6789032397843495747592) (lf 7852597305) (lf 7852597305))) (node (node (lf 172045) (lf 918841537910636588) (lf 172045) (lf 172045)) (node (lf 1548459) (lf 954858784151683102) (lf 1548459) (lf 1548459)) (node (lf 14832804045) (lf 698140415546802196) (lf 14832804045) (lf 14832804045)) (node (lf 3391773) (lf 1107962482066325516) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 90117) (lf 3408159) (lf 8560181039900245147660) (lf 90117)) (node (lf 2080563215) (lf 1008900885470511148) (lf 2080563215) (lf 2080563215)) (node (lf 1564827) (lf 819754091852234782) (lf 1564827) (lf 1564827)) (node (lf 6510338127) (lf 85222083657748) (lf 6510338127) (lf 6510338127))) (node (node (lf 1122313) (lf 3457359) (lf 9002902902068126203924) (lf 1122313)) (node (lf 92919941079177) (lf 963886874261880899) (lf 92919941079177) (lf 92919941079177)) (node (lf 11953868503918561476612) (lf 918839888374759488) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7449927719) (lf 1130512369261789222) (lf 7449927719) (lf 7449927719))) (node (node (lf 43433863536647) (lf 3473791) (lf 9076689888258703278118) (lf 43433863536647)) (node (lf 91277957943850287122169870) (lf 7895990169053459496976) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12322920488879339913230) (lf 9298167915131978907694) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 131407344877742) (lf 1130538759554515012) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1237015) (lf 98966985670686) (lf 7969885260326791331908) (lf 1237015)) (node (lf 9002857885867424645268) (lf 774702706307989528) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571270) (lf 1130533257969762312) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693418338862694456) (lf 9002641686692668473352) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 1335435) (lf 3457325) (lf 9076473702282449567758) (lf 1335435)) (node (lf 794641) (lf 1135002774548742190) (lf 794641) (lf 794641)) (node (lf 8389107765) (lf 1135007169977434142) (lf 8389107765) (lf 8389107765)) (node (lf 15101305049) (lf 1098963531162615828) (lf 15101305049) (lf 15101305049))) (node (node (lf 92919001325701) (lf 3440987) (lf 7305739397988488773654) (lf 92919001325701)) (node (lf 3154485291) (lf 6641512492847125954576) (lf 3154485291) (lf 3154485291)) (node (lf 14564253893) (lf 1135030262674980960) (lf 14564253893) (lf 14564253893)) (node (lf 7584161895) (lf 138001057775664) (lf 7584161895) (lf 7584161895))) (node (node (lf 26939175854093) (lf 819744752043212816) (lf 140750642249776) (lf 26939175854093)) (node (lf 62125695688721) (lf 9297978747454954586128) (lf 62125695688721) (lf 62125695688721)) (node (lf 8929188018558074372242) (lf 8265096208204882935862) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896691) (lf 140754334302278) (lf 16577896691) (lf 16577896691))) (node (node (lf 819738705199775878) (lf 116561319460894) (lf 9076861042636729712710) (lf 819738705199775878)) (node (lf 135802102669463) (lf 8265006119719660945432) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384981) (lf 1130494775330652172) (lf 14564384981) (lf 14564384981)) (node (lf 9335178535360133824700) (lf 8781325793804024987656) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10000343173) (lf 3408183) (lf 7969885230639977381902) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 963877534855512118) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309023) (lf 7516831774) (lf 4228309023) (lf 4228309023)) (node (lf 1925315) (lf 1044920335768289302) (lf 1925315) (lf 1925315))) (node (node (lf 13624500363) (lf 3342697) (lf 1153052356557783062) (lf 13624500363)) (node (lf 59926672416805) (lf 918813493921300496) (lf 59926672416805) (lf 59926672416805)) (node (lf 1908873) (lf 819749697698054188) (lf 1908873) (lf 1908873)) (node (lf 62129722662989) (lf 138005219033136) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 5570224147) (lf 1134996725959720976) (lf 140753326932016) (lf 5570224147)) (node (lf 12282388627) (lf 8265096187314162008080) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 123152819290190) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664461493) (lf 1130534363923857512) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1677893641) (lf 98967322124340) (lf 1153055659521900632) (lf 1677893641)) (node (lf 4362543159) (lf 94569274638366) (lf 4362543159) (lf 4362543159)) (node (lf 1827037) (lf 1098963530625744908) (lf 1827037) (lf 1827037)) (node (lf 3219847) (lf 9002983960264349253640) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617368583) (lf 3260741) (lf 738671705970737172) (lf 2617368583)) (node (lf 10847144907794593103878) (lf 1008918479804039244) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1153027620231151800) (lf 963864889532268588) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 1130522264732368932) (lf 16443580645) (lf 16443580645))) (node (node (lf 112709673787525) (lf 3408249) (lf 9076626836764408348708) (lf 112709673787525)) (node (lf 8707709974640019669132) (lf 92368641327120) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124504285601153036) (lf 7896026214343152943150) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9298226494919463764140) (lf 1130538758749208632) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5704425477) (lf 954870333587488792) (lf 9076770962947600744504) (lf 5704425477)) (node (lf 93091568025196665124454420) (lf 954846689523646488) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 47834326425623) (lf 1130493675550572552) (lf 47834326425623) (lf 47834326425623)) (node (lf 135805928128694) (lf 1108016360619688046) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 119307280490633) (lf 13087604848) (lf 9076897093423981297774) (lf 119307280490633)) (node (lf 864792845495992488) (lf 918828887084204062) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8389402717) (lf 891797947900542990) (lf 8389402717) (lf 8389402717)) (node (lf 3391755) (lf 9076473701182937939980) (lf 3391755) (lf 3391755))))) (node (node (node (node (lf 155659) (lf 3178789) (lf 1153040261258608652) (lf 155659)) (node (lf 532511) (lf 1135001675037114412) (lf 532511) (lf 532511)) (node (lf 2056371) (lf 954862082686615582) (lf 2056371) (lf 2056371)) (node (lf 778327) (lf 882790749048438804) (lf 778327) (lf 778327))) (node (node (lf 1188963496369373188) (lf 3391829) (lf 9076861015148939018260) (lf 1188963496369373188)) (node (lf 128104447402121) (lf 1135023667417153620) (lf 128104447402121) (lf 128104447402121)) (node (lf 14295801989) (lf 105564391473216) (lf 14295801989) (lf 14295801989)) (node (lf 16040927463) (lf 1130531060959739942) (lf 16040927463) (lf 16040927463))) (node (node (lf 81605370723237347941498886) (lf 878285499884830736) (lf 1153052357631524902) (lf 81605370723237347941498886)) (node (lf 131404458746023) (lf 7084360451406527102992) (lf 131404458746023) (lf 131404458746023)) (node (lf 15101173905) (lf 9298023803242437673012) (lf 15101173905) (lf 15101173905)) (node (lf 62129856946281) (lf 1130522267014070342) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 30238650327059) (lf 107214597963806) (lf 9076870048736472842308) (lf 30238650327059)) (node (lf 65424767508519) (lf 8264925054926368129048) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061472918) (lf 1130537656016338952) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072701) (lf 7969633025762309292040) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7158066364012550996100) (lf 3457327) (lf 1153012773601722382) (lf 7158066364012550996100)) (node (lf 10625756967207314849808) (lf 954862087988478004) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 12953559221) (lf 963875879145439262) (lf 12953559221) (lf 12953559221)) (node (lf 843877) (lf 140754333892628) (lf 843877) (lf 843877))) (node (node (lf 10268844169) (lf 3375457) (lf 7969885235038023893014) (lf 10268844169)) (node (lf 11745468587) (lf 684626313432203280) (lf 11745468587) (lf 11745468587)) (node (lf 1630345) (lf 7527055302971760164908) (lf 1630345) (lf 1630345)) (node (lf 15638241449) (lf 138001997414448) (lf 15638241449) (lf 15638241449))) (node (node (lf 1140957193) (lf 878307490117713936) (lf 1044953867785797680) (lf 1140957193)) (node (lf 62126769446929) (lf 7896071233846752313360) (lf 62126769446929) (lf 62126769446929)) (node (lf 46734814781461) (lf 9298167919530025418806) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880243) (lf 1130533263338471512) (lf 16577880243) (lf 16577880243))) (node (node (lf 963870386017198214) (lf 123151745310750) (lf 8781695132953935151192) (lf 963870386017198214)) (node (lf 135802505322663) (lf 8265060162915189489688) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384921) (lf 1130504670935449612) (lf 14564384921) (lf 14564384921)) (node (lf 210014103650366) (lf 8781388844198808289288) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 11074117765) (lf 3391803) (lf 8781623034677966864398) (lf 11074117765)) (node (lf 99517145063557) (lf 107214598438966) (lf 99517145063557) (lf 99517145063557)) (node (lf 516127) (lf 116555749425182) (lf 516127) (lf 516127)) (node (lf 8929278100447367282850) (lf 1130534358420930582) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42334217674763) (lf 3309933) (lf 828752495148138532) (lf 42334217674763)) (node (lf 90673421238059478307651620) (lf 1008885487810887696) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5302231115) (lf 7896125292435443646508) (lf 5302231115) (lf 5302231115)) (node (lf 68726792233005) (lf 1130511270958104632) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161191059) (lf 83567380250648) (lf 140753863868464) (lf 14161191059)) (node (lf 31339638579237) (lf 963849492611383312) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002018649834406084) (lf 1008923971792142422) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135041812513849524) (lf 1130538761970434152) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 48929945329673) (lf 107214598897718) (lf 1153051262549065832) (lf 48929945329673)) (node (lf 3825639449) (lf 105564391079966) (lf 3825639449) (lf 3825639449)) (node (lf 1827027) (lf 140747891376140) (lf 1827027) (lf 1827027)) (node (lf 3416479) (lf 1153051256106614792) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4765048839) (lf 3211591) (lf 9002758786880050085908) (lf 4765048839)) (node (lf 96218610196615) (lf 1135019267223158860) (lf 96218610196615) (lf 96218610196615)) (node (lf 565315) (lf 810743601713020974) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 1071946881670430756) (lf 15906676933) (lf 15906676933))) (node (node (lf 918813498284261508) (lf 3219847) (lf 8781713118765142343716) (lf 918813498284261508)) (node (lf 26941189349391) (lf 6715389541134645952528) (lf 26941189349391) (lf 26941189349391)) (node (lf 13758931085) (lf 8265006131814288850990) (lf 13758931085) (lf 13758931085)) (node (lf 7584211047) (lf 1130512371275055172) (lf 7584211047) (lf 7584211047))) (node (node (lf 117108257235091) (lf 1008895936929988632) (lf 9003056044246666379320) (lf 117108257235091)) (node (lf 103916265447589) (lf 1134990677302820888) (lf 103916265447589) (lf 103916265447589)) (node (lf 103366625961301253300994070) (lf 137997836484616) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986913385) (lf 1130538762775740532) (lf 7986913385) (lf 7986913385))) (node (node (lf 972861642219094152) (lf 878297596391964716) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499755) (lf 1008900880973791262) (lf 499755) (lf 499755)) (node (lf 761941) (lf 1130531059349127182) (lf 761941) (lf 761941)) (node (lf 3244303) (lf 7969732107153134878732) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 9076861010750892507148) (lf 1204357)) (node (lf 6509813785) (lf 918841538044854318) (lf 6509813785) (lf 6509813785)) (node (lf 9224227824150015983770) (lf 1135006070465789982) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778271) (lf 972862741596012564) (lf 778271) (lf 778271))) (node (node (lf 92918464454791) (lf 3408215) (lf 747680004737122326) (lf 92918464454791)) (node (lf 128105521160329) (lf 123158389456992) (lf 128105521160329) (lf 128105521160329)) (node (lf 1630279) (lf 11275206734) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 1130534359494672422) (lf 16577847527) (lf 16577847527))) (node (node (lf 79174434898054) (lf 92369916657680) (lf 972878680487821360) (lf 79174434898054)) (node (lf 1071952929991475342) (lf 8264952072126085890064) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5839167571) (lf 7896161325630509187124) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792662171752) (lf 1130533262130511942) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 47832447049751) (lf 112161125400606) (lf 9002983994349209714758) (lf 47832447049751)) (node (lf 65424633159703) (lf 7084369463003828371480) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401685) (lf 140754333794312) (lf 5973401685) (lf 5973401685)) (node (lf 14020088509751603462204) (lf 9002650693891923230728) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 2483101701) (lf 3244337) (lf 1098956382188994574) (lf 2483101701)) (node (lf 1368227) (lf 1008905283517022260) (lf 1368227) (lf 1368227)) (node (lf 16980091061) (lf 954875276826345502) (lf 16980091061) (lf 16980091061)) (node (lf 1990885) (lf 85222217875478) (lf 1990885) (lf 1990885))) (node (node (lf 1138699) (lf 3514795) (lf 8781623039076013375510) (lf 1138699)) (node (lf 15772016811) (lf 684626315713904656) (lf 15772016811) (lf 15772016811)) (node (lf 1777861) (lf 810742496161595436) (lf 1777861) (lf 1777861)) (node (lf 16040960235) (lf 138004279394352) (lf 16040960235) (lf 16040960235))) (node (node (lf 79724190736521) (lf 107212048023568) (lf 1108004263508508720) (lf 79724190736521)) (node (lf 11216124835161333661712) (lf 918813494055895056) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 51132995510293) (lf 8265096213702441074752) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852679253) (lf 1130537661385048152) (lf 7852679253) (lf 7852679253))) (node (node (lf 13745439023113) (lf 13087146014) (lf 8781713147352444665944) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 83570400542744) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272217) (lf 1130512367516958732) (lf 15101272217) (lf 15101272217)) (node (lf 17249042624) (lf 972852292208689160) (lf 17249042624) (lf 17249042624)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 9076842997451894620174) (lf 13221798021)) (node (lf 6641602578041397330052) (lf 954870336271843392) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 105565935550638) (lf 1135024762163740702) (lf 105565935550638) (lf 105565935550638)) (node (lf 7047258181) (lf 747687708499165220) (lf 7047258181) (lf 7047258181))) (node (node (lf 3020005381) (lf 3375473) (lf 1044925280483147812) (lf 3020005381)) (node (lf 130303739125925) (lf 783718703803252752) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 1008900880974069804) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639725) (lf 1044936279022436408) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7748434236364146507923) (lf 783709901133471768) (lf 8560181064089500958776) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 1134986279256981520) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 1130480481410842632) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986896951) (lf 1130534364192292972) (lf 7986896951) (lf 7986896951))) (node (node (lf 48932092846089) (lf 11275624526) (lf 1153055660595642472) (lf 48932092846089)) (node (lf 101717107974297) (lf 117659019165726) (lf 101717107974297) (lf 101717107974297)) (node (lf 1728715) (lf 738675560569667598) (lf 1728715) (lf 1728715)) (node (lf 3547567) (lf 6789041407241773760524) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 3342663) (lf 1107966880112836628) (lf 13355786375)) (node (lf 127004935774343) (lf 117653516173379) (lf 127004935774343) (lf 127004935774343)) (node (lf 1614019) (lf 1008901985317683246) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 140748495478820) (lf 15369543845) (lf 15369543845))) (node (node (lf 918828891648401540) (lf 3441021) (lf 9076870031144286797860) (lf 918828891648401540)) (node (lf 34637904994319) (lf 7822194185559232315408) (lf 34637904994319) (lf 34637904994319)) (node (lf 61028197556295) (lf 1008901980485697582) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856700463) (lf 1130531062973005892) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117110136316053) (lf 1134996726496591896) (lf 9003074058645175894072) (lf 117110136316053)) (node (lf 103915996881045) (lf 92369177919512) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441649815) (lf 1130511267736879112) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986815033) (lf 140754334695542) (lf 7986815033) (lf 7986815033))) (node (node (lf 972878684850651272) (lf 864785697394393132) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1414164371881738282) (lf 819750793317302302) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 15101305045) (lf 1098963530759962638) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 972854491231944716) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 1153055654421626892) (lf 1204359)) (node (lf 204817) (lf 1008901984982138926) (lf 204817) (lf 204817)) (node (lf 532541) (lf 954863182198259742) (lf 532541) (lf 532541)) (node (lf 6510338137) (lf 1062934734143586324) (lf 6510338137) (lf 6510338137))) (node (node (lf 11342520455) (lf 3211609) (lf 891795194289455126) (lf 11342520455)) (node (lf 8560118005452542083208) (lf 138551552344176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15503909063) (lf 116559507750996) (lf 15503909063) (lf 15503909063)) (node (lf 16577781927) (lf 1130538757541249062) (lf 16577781927) (lf 16577781927))) (node (node (lf 95667109314694) (lf 783715955024183312) (lf 1098979471933243440) (lf 95667109314694)) (node (lf 35737416622125) (lf 819734302253563920) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916691) (lf 8265006136212335362102) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792527921200) (lf 1130537660177088582) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 118207768879251) (lf 5235040286) (lf 8781695123058330501190) (lf 118207768879251)) (node (lf 93696104730989123407757334) (lf 7527136356769936703512) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385241) (lf 698140415009931276) (lf 5973385241) (lf 5973385241)) (node (lf 141304224653533) (lf 7969660047360073564168) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 2483200005) (lf 3391797) (lf 8560117990604973473806) (lf 2483200005)) (node (lf 29140078338053) (lf 100066497511478) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362592303) (lf 1135019264605519902) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 1130511268676403222) (lf 1990887) (lf 1990887))) (node (node (lf 11476770955) (lf 3178857) (lf 1153049058022850582) (lf 11476770955)) (node (lf 26941055131661) (lf 783705503086919696) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564237449) (lf 9297969755648862617644) (lf 14564237449) (lf 14564237449)) (node (lf 16040943787) (lf 138004682096688) (lf 16040943787) (lf 16040943787))) (node (node (lf 79724123619464) (lf 79172353679376) (lf 1108013059601662000) (lf 79724123619464)) (node (lf 7717969971) (lf 9298077826646756917264) (lf 7717969971) (lf 7717969971)) (node (lf 102762974726248130400632852) (lf 9298167925027583557696) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329169461) (lf 140754334449752) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5972893719) (lf 94569275613228) (lf 9003083083436616695896) (lf 5972893719)) (node (lf 1515577) (lf 9298122867041077215256) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 1130531059214909452) (lf 761931) (lf 761931)) (node (lf 141304157438144) (lf 1107960283043069960) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 1153052356020912142) (lf 1543577607)) (node (lf 8412526040113556504708) (lf 105560633008192) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744825) (lf 783720904437121068) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852564549) (lf 882795697320525860) (lf 7852564549) (lf 7852564549))) (node (node (lf 95117487743115) (lf 3506545) (lf 1107975676205858852) (lf 95117487743115)) (node (lf 846771849111306380) (lf 918826692624613392) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 42336231399437) (lf 9298167914032467279916) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135037413930598604) (lf 1071957876786708536) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 46732801122323) (lf 878301993096364056) (lf 8560262128882793775160) (lf 46732801122323)) (node (lf 64324987297813) (lf 819738698689265688) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254343) (lf 1130484879457419272) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986667575) (lf 1130538762238869612) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715094462601) (lf 123156577386531) (lf 1153052362329145452) (lf 101715094462601)) (node (lf 106115288703145) (lf 783720896249823262) (lf 106115288703145) (lf 106115288703145)) (node (lf 1663131) (lf 137998239137806) (lf 1663131) (lf 1663131)) (node (lf 3227913) (lf 8707502790911056789516) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208417415) (lf 3457357) (lf 8707691946493453205524) (lf 11208417415)) (node (lf 8486285992611741450374) (lf 7516831811) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1613893) (lf 1135006073419169844) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 1130504672680280102) (lf 7986815079) (lf 7986815079))) (node (node (lf 43433863553039) (lf 3359103) (lf 140748628820006) (lf 43433863553039)) (node (lf 34637770711055) (lf 6715398548333900709904) (lf 34637770711055) (lf 34637770711055)) (node (lf 61028197523471) (lf 8265096203806836424750) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449731119) (lf 1130534361507938372) (lf 7449731119) (lf 7449731119))) (node (node (lf 954862087250813074) (lf 107213926793246) (lf 1153052358839484472) (lf 954862087250813074)) (node (lf 9002857885867424759972) (lf 7527046284777389129752) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116164759) (lf 1130522262853320712) (lf 135804116164759) (lf 135804116164759)) (node (lf 7852466233) (lf 7305541231908302716936) (lf 7852466233) (lf 7852466233))) (node (node (lf 761877) (lf 94568939372588) (lf 761877) (lf 761877)) (node (lf 1548443) (lf 963865983540641822) (lf 1548443) (lf 1548443)) (node (lf 16980353237) (lf 1130485979774369812) (lf 16980353237) (lf 16980353237)) (node (lf 3440925) (lf 7969822179145682452492) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 90119) (lf 3440927) (lf 8560262104693537964044) (lf 90119)) (node (lf 10551960982613777367054) (lf 1008913530458210348) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 2056383) (lf 864790088797028382) (lf 2056383) (lf 2056383)) (node (lf 794719) (lf 137998641790996) (lf 794719) (lf 794719))) (node (node (lf 9739988966106397196292) (lf 3490127) (lf 8707836061681529323540) (lf 9739988966106397196292)) (node (lf 128104447402149) (lf 963886881576763476) (lf 128104447402149) (lf 128104447402149)) (node (lf 11953940561512599404548) (lf 105564391194688) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7986798663) (lf 972868789379727398) (lf 7986798663) (lf 7986798663))) (node (node (lf 43433863667727) (lf 3506559) (lf 9076861025044543668262) (lf 43433863667727)) (node (lf 91277957943850287122137102) (lf 8264925050528321617936) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644899552838074382) (lf 8264961099116549947444) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040935598) (lf 140750642962500) (lf 16040935598) (lf 16040935598))) (node (node (lf 30238650343447) (lf 98960543219742) (lf 8560181070686570725444) (lf 30238650343447)) (node (lf 1499191) (lf 7084333434206809341976) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 1071941932593037320) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072827) (lf 9076428662987640897544) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597579) (lf 3506477) (lf 738668407435853838) (lf 1597579)) (node (lf 794689) (lf 819754099167117364) (lf 794689) (lf 794689)) (node (lf 499757) (lf 918839882200645662) (lf 499757) (lf 499757)) (node (lf 17248821469) (lf 1130537656821645332) (lf 17248821469) (lf 17248821469))) (node (node (lf 10268778629) (lf 3473755) (lf 8781478923887937257494) (lf 10268778629)) (node (lf 3020251147) (lf 6715299469142098378768) (lf 3020251147) (lf 3020251147)) (node (lf 15637995717) (lf 138549740404848) (lf 15637995717) (lf 15637995717)) (node (lf 7584161893) (lf 107762541953072) (lf 7584161893) (lf 7584161893))) (node (node (lf 1140973577) (lf 878301992559493136) (lf 972886377069330480) (lf 1140973577)) (node (lf 35737416605713) (lf 7527136352371890192400) (lf 35737416605713) (lf 35737416605713)) (node (lf 1744981) (lf 8265105215404137693238) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 1044953871208480856) (lf 16443662547) (lf 16443662547))) (node (node (lf 963853893275631750) (lf 117658683621406) (lf 1153051260267364422) (lf 963853893275631750)) (node (lf 100617327796375) (lf 864774698855563288) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441764505) (lf 85221546786828) (lf 119311441764505) (lf 119311441764505)) (node (lf 210014640652382) (lf 9076473698983914684424) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 11074084997) (lf 3424567) (lf 8781541969884674048014) (lf 11074084997)) (node (lf 99517413531813) (lf 1008906383028650038) (lf 99517413531813) (lf 99517413531813)) (node (lf 516151) (lf 138546787237918) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 1130531059885998102) (lf 1925283) (lf 1925283))) (node (node (lf 7453250302387237781643) (lf 3391851) (lf 1153055655092715542) (lf 7453250302387237781643)) (node (lf 59926672416781) (lf 79170071937040) (lf 59926672416781) (lf 59926672416781)) (node (lf 15638143113) (lf 7527136367765052981292) (lf 15638143113) (lf 15638143113)) (node (lf 68727060930637) (lf 17181138992) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10109185075051545919507) (lf 1134986279256612880) (lf 1108016358136594480) (lf 10109185075051545919507)) (node (lf 16308953267) (lf 954842293356625936) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771093) (lf 9298122900026426048596) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664330421) (lf 1099005862830047336) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3825410069) (lf 107214464679988) (lf 1153056759033544792) (lf 3825410069)) (node (lf 3825655833) (lf 95668786282526) (lf 3825655833) (lf 3825655833)) (node (lf 1810643) (lf 1130537656284774412) (lf 1810643) (lf 1810643)) (node (lf 3227907) (lf 9076770936559321677832) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764852231) (lf 3293509) (lf 8707601874500905631764) (lf 4764852231)) (node (lf 10847144912192639614982) (lf 112161125695564) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 140750441922748) (lf 1008900885806055468) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638241477) (lf 1044925283906158628) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552868493) (lf 3424633) (lf 7969885242734605287460) (lf 112711552868493)) (node (lf 1062952877763625100) (lf 1134999474738790416) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15906480331) (lf 8264961095818015064110) (lf 15906480331) (lf 15906480331)) (node (lf 1135037413527748780) (lf 140749837656120) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 5704687637) (lf 963859940656201752) (lf 1153040264211398712) (lf 5704687637)) (node (lf 101716973740197) (lf 963853888912605208) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232641372183) (lf 747682759421771784) (lf 52232641372183) (lf 52232641372183)) (node (lf 1112522164304265398) (lf 1130538762373087342) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 119309428007061) (lf 138549740724348) (lf 1153056760509939822) (lf 119309428007061)) (node (lf 833265998702641304) (lf 94563234840606) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 794717) (lf 1130512367651176462) (lf 794717) (lf 794717)) (node (lf 3195149) (lf 1153003977374351372) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 8707908114877520871436) (lf 77978150488493595035746308)) (node (lf 794655) (lf 810743601377476654) (lf 794655) (lf 794655)) (node (lf 1400987) (lf 963869282075574302) (lf 1400987) (lf 1400987)) (node (lf 6376054815) (lf 1130511268542185492) (lf 6376054815) (lf 6376054815))) (node (node (lf 1188963496839159814) (lf 3424597) (lf 1153055654958497812) (lf 1188963496839159814)) (node (lf 101716168319113) (lf 1008923977362178134) (lf 101716168319113) (lf 101716168319113)) (node (lf 15369543813) (lf 1008918477992099916) (lf 15369543813) (lf 15369543813)) (node (lf 16577798375) (lf 1062940781927301158) (lf 16577798375) (lf 16577798375))) (node (node (lf 96216999387275) (lf 89619861585936) (lf 9076897053841562697766) (lf 96216999387275)) (node (lf 131403384938639) (lf 7527082309176361648144) (lf 131403384938639) (lf 131403384938639)) (node (lf 1843345) (lf 8265060178308352278580) (lf 1843345) (lf 1843345)) (node (lf 62129856946225) (lf 1044943975603830854) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 47830836371475) (lf 105564055535646) (lf 8560262136579375169606) (lf 47830836371475)) (node (lf 65424767508503) (lf 783709905562746904) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 1107970729612066824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711436585663037500) (lf 8559928836122088685576) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1089541) (lf 3522863) (lf 828740400520232974) (lf 1089541)) (node (lf 303139) (lf 954870335466537012) (lf 303139) (lf 303139)) (node (lf 12953559213) (lf 1008911876090232862) (lf 12953559213) (lf 12953559213)) (node (lf 106994141370981130044981282) (lf 738675561106538518) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11342585993) (lf 3408225) (lf 8560181045397803286550) (lf 11342585993)) (node (lf 11611234443) (lf 7822104113566684741648) (lf 11611234443) (lf 11611234443)) (node (lf 15638143175) (lf 8264925065921484406828) (lf 15638143175) (lf 15638143175)) (node (lf 128108541542568) (lf 118757658394672) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 26939175837705) (lf 918813493921603600) (lf 1062968266563715120) (lf 26939175837705)) (node (lf 11215908654132681342992) (lf 8265006115321614434320) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 51133264076869) (lf 8265060184905422045248) (lf 51133264076869) (lf 51133264076869)) (node (lf 16309182643) (lf 1071975468972752984) (lf 16309182643) (lf 16309182643))) (node (node (lf 963870385950048390) (lf 123158389325854) (lf 9003056061838852423768) (lf 963870385950048390)) (node (lf 135801968320663) (lf 918817894384107544) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272277) (lf 882790748511567884) (lf 15101272277) (lf 15101272277)) (node (lf 1720439936224313406) (lf 1153011673687425032) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 13221601413) (lf 3440955) (lf 9002983963562884136974) (lf 13221601413)) (node (lf 125906229469349) (lf 1135007172595253302) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575607) (lf 1135023662652096542) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 1098963531296833558) (lf 1876069) (lf 1876069))) (node (node (lf 3020038157) (lf 3342701) (lf 882795691481890852) (lf 3020038157)) (node (lf 90673421184014633310388236) (lf 79172353638416) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7181279307) (lf 8265060173910305767468) (lf 7181279307) (lf 7181279307)) (node (lf 110016382146554406048989228) (lf 891813891691561016) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12013723795) (lf 107212584501272) (lf 140753998102576) (lf 12013723795)) (node (lf 31339638579221) (lf 9298122862643030704144) (lf 31339638579221) (lf 31339638579221)) (node (lf 8117540287063797563540) (lf 1135024762163953750) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1103514964915290292) (lf 140753058881640) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3825410057) (lf 107215269986368) (lf 9076870068527682142312) (lf 3825410057)) (node (lf 11511056563710617616408) (lf 112161460944926) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1827019) (lf 698139315632504846) (lf 1827019) (lf 1827019)) (node (lf 3449251) (lf 9003083039456151584776) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9597689991) (lf 3227975) (lf 1062930883168043028) (lf 9597689991)) (node (lf 127005338443943) (lf 1135019264605519939) (lf 127005338443943) (lf 127005338443943)) (node (lf 581699) (lf 864786797241565230) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 1098968479434702884) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046280383705464964) (lf 3375485) (lf 9003074047650059616292) (lf 7527046280383705464964)) (node (lf 34637904994343) (lf 7084324422609508073488) (lf 34637904994343) (lf 34637904994343)) (node (lf 15906480269) (lf 864786793483468846) (lf 15906480269) (lf 15906480269)) (node (lf 62129856897071) (lf 972885282054144068) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117110136283283) (lf 1008913529116033048) (lf 9076843020541638803512) (lf 117110136283283)) (node (lf 101716973625493) (lf 774711505085366296) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 828747552714588168) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913369) (lf 140753864188020) (lf 7986913369) (lf 7986913369))) (node (node (lf 972878684850667668) (lf 810742501865848876) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 516147) (lf 94565516541982) (lf 516147) (lf 516147)) (node (lf 8389369933) (lf 1062934733740933134) (lf 8389369933) (lf 8389369933)) (node (lf 3490067) (lf 8707601870102859120652) (lf 3490067) (lf 3490067))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 1153051256375050252) (lf 1335429)) (node (lf 4362330129) (lf 95662746656814) (lf 4362330129) (lf 4362330129)) (node (lf 1548349) (lf 864791188308672542) (lf 1548349) (lf 1548349)) (node (lf 15101321431) (lf 1130522263658627092) (lf 15101321431) (lf 15101321431))) (node (node (lf 9731907719) (lf 3424599) (lf 9076545764274534137878) (lf 9731907719)) (node (lf 828755251310133384) (lf 1135030262339436640) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12027736546106338197510) (lf 138549740404814) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911047) (lf 1098969578946330662) (lf 16040911047) (lf 16040911047))) (node (node (lf 783705509597364358) (lf 107213659176976) (lf 1044936275599491120) (lf 783705509597364358)) (node (lf 1071961176664260750) (lf 810727105280507920) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7718215763) (lf 8265096207105371308084) (lf 7718215763) (lf 7718215763)) (node (lf 13577312605488510992432) (lf 1071965573368102982) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 84022336846697872777953286) (lf 112155286855710) (lf 9076770970644182138950) (lf 84022336846697872777953286)) (node (lf 93696104730989123407855654) (lf 819738700300075032) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288983) (lf 698136016963354636) (lf 6510288983) (lf 6510288983)) (node (lf 141304224719085) (lf 9076437670186895654920) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630585349) (lf 3309873) (lf 1107963581577953294) (lf 4630585349)) (node (lf 1400995) (lf 1008913530995081268) (lf 1400995) (lf 1400995)) (node (lf 16980091053) (lf 963882476215304222) (lf 16980091053) (lf 16980091053)) (node (lf 1876163) (lf 137998776008726) (lf 1876163) (lf 1876163))) (node (node (lf 1006739467) (lf 3539297) (lf 9076770944255903072278) (lf 1006739467)) (node (lf 15771984011) (lf 9297843639466133225488) (lf 15771984011) (lf 15771984011)) (node (lf 1908933) (lf 7822230229749414133804) (lf 1908933) (lf 1908933)) (node (lf 15906726091) (lf 129752774836272) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956877) (lf 963877532305375248) (lf 140751984590896) (lf 9731956877)) (node (lf 1466419) (lf 7822338300747308433424) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 9298113881832055013440) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566549) (lf 1108004265991782488) (lf 8389566549) (lf 8389566549))) (node (node (lf 48929945346069) (lf 138549404860446) (lf 9003074076237361938520) (lf 48929945346069)) (node (lf 9076626847213796245654) (lf 8265096191712208519192) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008925627905638552) (lf 972862741059141644) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 141304157438144) (lf 1062924286098276360) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 7231862348606289805445) (lf 3375425) (lf 9076861011850404134926) (lf 7231862348606289805445)) (node (lf 8412526040113757855906) (lf 1008911880586788928) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581121) (lf 123152819290142) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 90170355744804) (lf 7047258149) (lf 7047258149))) (node (node (lf 5167489029) (lf 3408241) (lf 1062939679261065252) (lf 5167489029)) (node (lf 103915460010125) (lf 810740301567524880) (lf 103915460010125) (lf 103915460010125)) (node (lf 15772246155) (lf 8265096202707324796972) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590573) (lf 1130531062167699512) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1220629) (lf 783715955561054232) (lf 8707755016679445807160) (lf 1220629)) (node (lf 31339638464533) (lf 92369177526296) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834291348) (lf 698136016694919176) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 974935) (lf 1099008061853302892) (lf 974935) (lf 974935))) (node (node (lf 84122774184073) (lf 11274928195) (lf 1153056760107286632) (lf 84122774184073)) (node (lf 106115288719529) (lf 123156577386526) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056403) (lf 747682759824424974) (lf 2056403) (lf 2056403)) (node (lf 3383707) (lf 7305550241306580729868) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10134610055) (lf 3244363) (lf 140747420860436) (lf 10134610055)) (node (lf 100617059360903) (lf 123151745400899) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630403) (lf 95668786823214) (lf 1630403) (lf 1630403)) (node (lf 9003074085041038983332) (lf 140754334023716) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1171471) (lf 3473789) (lf 1153055656032239652) (lf 1171471)) (node (lf 61026184060943) (lf 8264916043329066860560) (lf 61026184060943) (lf 61026184060943)) (node (lf 43435743043599) (lf 95665028448302) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449960495) (lf 1062957274601717828) (lf 7449960495) (lf 7449960495))) (node (node (lf 117110136283269) (lf 11275624478) (lf 9076861034940148318264) (lf 117110136283269)) (node (lf 134702859460757) (lf 954855490180513816) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804250415255) (lf 891797947497889800) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986683961) (lf 5239505895649074839560) (lf 7986683961) (lf 7986683961))) (node (node (lf 1269907) (lf 878307491996762156) (lf 1269907) (lf 1269907)) (node (lf 1564861) (lf 864786790262095902) (lf 1564861) (lf 1564861)) (node (lf 15101305037) (lf 1107970730014720014) (lf 15101305037) (lf 15101305037)) (node (lf 3277079) (lf 1062926485121531916) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 675618012652552206) (lf 1335431)) (node (lf 532505) (lf 1008913530592428078) (lf 532505) (lf 532505)) (node (lf 8389140541) (lf 963870381587218462) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457348696) (lf 1130533258775068692) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 84122371432581) (lf 3277145) (lf 972859988790083606) (lf 84122371432581)) (node (lf 1044936279962468488) (lf 684626310210977808) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14430036103) (lf 1135023665605214292) (lf 14430036103) (lf 14430036103)) (node (lf 15503777959) (lf 140748629696550) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187857) (lf 878297594512916496) (lf 1107986671322202160) (lf 1187857)) (node (lf 26941189365777) (lf 7896026197850478526480) (lf 26941189365777) (lf 26941189365777)) (node (lf 16309215443) (lf 7822338321638029361206) (lf 16309215443) (lf 16309215443)) (node (lf 1990771) (lf 1107994370387132486) (lf 1990771) (lf 1990771))) (node (node (lf 100615582834823) (lf 13086867486) (lf 9003056051943247773766) (lf 100615582834823)) (node (lf 101717107957911) (lf 864774696573861912) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288921) (lf 1130485979237498892) (lf 6510288921) (lf 6510288921)) (node (lf 141304224653501) (lf 8781316786604770230280) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4630683653) (lf 3424565) (lf 8781478919489890746382) (lf 4630683653)) (node (lf 10773132750418740527108) (lf 100060793167926) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362592287) (lf 116553870327838) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 891797948437413910) (lf 1892547) (lf 1892547))) (node (node (lf 13624254603) (lf 3211625) (lf 9076861016248450646038) (lf 13624254603)) (node (lf 24741897609229) (lf 810727101253795856) (lf 24741897609229) (lf 24741897609229)) (node (lf 15637979273) (lf 7084369473998944649260) (lf 15637979273) (lf 15637979273)) (node (lf 15772246187) (lf 134150821412912) (lf 15772246187) (lf 15772246187))) (node (node (lf 1204243) (lf 89619862257680) (lf 140753058463792) (lf 1204243)) (node (lf 12282405043) (lf 79172354031632) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 1008918474234003532) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664576213) (lf 1062977065811017832) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 31337759301641) (lf 107213927809068) (lf 9076870059731589120088) (lf 31337759301641)) (node (lf 35737953558581) (lf 1008889886931681304) (lf 35737953558581) (lf 35737953558581)) (node (lf 778323) (lf 1062934733606715404) (lf 778323) (lf 778323)) (node (lf 3162371) (lf 140746615554056) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 9076897040647423164430) (lf 2617319431)) (node (lf 1368103) (lf 107215269527616) (lf 1368103) (lf 1368103)) (node (lf 141300197728441) (lf 810742502201393196) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852564517) (lf 891802896575283236) (lf 7852564517) (lf 7852564517))) (node (node (lf 112709673787531) (lf 3506547) (lf 140748494602276) (lf 112709673787531)) (node (lf 1062952877763674276) (lf 92368641048592) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928551661581) (lf 7822230230848925761582) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598572) (lf 1130534360702631992) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3556974613) (lf 878307490654584856) (lf 8707836081472738623544) (lf 3556974613)) (node (lf 93089501971846011145191444) (lf 864774695634059288) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48934106488855) (lf 698140414741495816) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805189939383) (lf 140753327317100) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 119307280507017) (lf 123156577935456) (lf 9076897092324469669996) (lf 119307280507017)) (node (lf 106115288703129) (lf 810742494416699422) (lf 106115288703129) (lf 106115288703129)) (node (lf 9224371956932425629850) (lf 828747553117241358) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3260681) (lf 8781289767206029213708) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13355901063) (lf 3490125) (lf 8781478922788425629716) (lf 13355901063)) (node (lf 8486322021408760414342) (lf 13087146062) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 55531042086981) (lf 963870387090407478) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274567) (lf 882796796832153638) (lf 7047274567) (lf 7047274567))) (node (node (lf 25840603750411) (lf 3383707) (lf 7305739406784581795878) (lf 25840603750411)) (node (lf 61026049777679) (lf 7084333429808762830864) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920488879339946054) (lf 8265105211006091182126) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 110620845065368920025317422) (lf 1098986071620747332) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822230218758660702340) (lf 95668450738206) (lf 9076897063737167347768) (lf 7822230218758660702340)) (node (lf 9002857885867424759956) (lf 774702704026288152) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068487) (lf 1044920334828765192) (lf 135804653068487) (lf 135804653068487)) (node (lf 7047159865) (lf 7969624018563054534664) (lf 7047159865) (lf 7047159865))) (node (node (lf 499725) (lf 107213927071788) (lf 499725) (lf 499725)) (node (lf 2056381) (lf 1008901980485435422) (lf 2056381) (lf 2056381)) (node (lf 16980353229) (lf 738675560972320788) (lf 16980353229) (lf 16980353229)) (node (lf 3490077) (lf 8560117989505461846028) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155655) (lf 3490079) (lf 8707836057283482812428) (lf 155655)) (node (lf 253977) (lf 94568939651116) (lf 253977) (lf 253977)) (node (lf 1466539) (lf 918833285130780702) (lf 1466539) (lf 1466539)) (node (lf 6510338079) (lf 828747553519894548) (lf 6510338079) (lf 6510338079))) (node (node (lf 9739988966106397196292) (lf 3539279) (lf 9002983966861419020308) (lf 9739988966106397196292)) (node (lf 101716168335497) (lf 1008922877850550356) (lf 101716168335497) (lf 101716168335497)) (node (lf 11953940565910645915652) (lf 954868685393788992) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986798631) (lf 1130522264866586662) (lf 7986798631) (lf 7986798631))) (node (node (lf 81604190059559036492267526) (lf 3539327) (lf 1153051258119880742) (lf 81604190059559036492267526)) (node (lf 131403384971431) (lf 783705507516235792) (lf 131403384971431) (lf 131403384971431)) (node (lf 1843405) (lf 7822284277342989189172) (lf 1843405) (lf 1843405)) (node (lf 16040902830) (lf 140754334285892) (lf 16040902830) (lf 16040902830))) (node (node (lf 47830836387863) (lf 100066497314846) (lf 9076861041537218084932) (lf 47830836387863)) (node (lf 31339772796967) (lf 783709903281045528) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571222) (lf 1130534357481406472) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056435) (lf 6789041405042750504968) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1335443) (lf 3359023) (lf 747675606690611214) (lf 1335443)) (node (lf 4362280977) (lf 918833290969448500) (lf 4362280977) (lf 4362280977)) (node (lf 8389107757) (lf 105558351282206) (lf 8389107757) (lf 8389107757)) (node (lf 17248821465) (lf 1130538756333289492) (lf 17248821465) (lf 17248821465))) (node (node (lf 11342520453) (lf 3490139) (lf 1153022669743390742) (lf 11342520453)) (node (lf 3154468875) (lf 7084234350616960499728) (lf 3154468875) (lf 3154468875)) (node (lf 1777863) (lf 6641611587432091074604) (lf 1777863) (lf 1777863)) (node (lf 1621357445551800420) (lf 138001863180336) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 26939175854089) (lf 864780748316999696) (lf 1062958370958917680) (lf 26939175854089)) (node (lf 62126769446957) (lf 864770298527350800) (lf 62126769446957) (lf 62126769446957)) (node (lf 48933972369477) (lf 963870383332311094) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662515) (lf 1130531064315183192) (lf 16443662515) (lf 16443662515))) (node (node (lf 963870386017198226) (lf 117660831105054) (lf 9076870049835984470086) (lf 963870386017198226)) (node (lf 135801968418983) (lf 9298023787849274884120) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101272279) (lf 137998104920076) (lf 15101272279) (lf 15101272279)) (node (lf 210014640652350) (lf 1153003977105915912) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 13221568645) (lf 3277113) (lf 9076689875064563744782) (lf 13221568645)) (node (lf 95119098552453) (lf 1008913531129298998) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228243487) (lf 963886874261880862) (lf 4228243487) (lf 4228243487)) (node (lf 1990851) (lf 1062934734277804054) (lf 1990851) (lf 1990851))) (node (node (lf 1155085) (lf 3195245) (lf 1153056754604359702) (lf 1155085)) (node (lf 59926403915789) (lf 954842291477135376) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044953874094915720) (lf 8265006130714777223212) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 68727060930605) (lf 17181925424) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10134659219) (lf 1135014318145765392) (lf 140753461166128) (lf 10134659219)) (node (lf 8929043885775664726162) (lf 9298113855443775946768) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510330671253) (lf 1008922872280514644) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135041812513980628) (lf 1130537662458789992) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5972893717) (lf 100066832859171) (lf 8781713156148537688168) (lf 5972893717)) (node (lf 35737953542169) (lf 98967321215006) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056413) (lf 1107970729880502284) (lf 2056413) (lf 2056413)) (node (lf 3293443) (lf 8781713103371979554824) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617434119) (lf 3342661) (lf 9002749779680795328532) (lf 2617434119)) (node (lf 88859811120685952352403462) (lf 112157702848579) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140750441922744) (lf 94569275195436) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638241445) (lf 1062939682415673380) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552835717) (lf 3449251) (lf 8560181053094384680996) (lf 112711552835717)) (node (lf 1433647) (lf 6420241635954756255760) (lf 1433647) (lf 1433647)) (node (lf 13758980237) (lf 819750797209681966) (lf 13758980237) (lf 13758980237)) (node (lf 1957999) (lf 140754334187576) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840614172431630340) (lf 963853888912908312) (lf 8707908139066776682552) (lf 83418980840614172431630340)) (node (lf 101716973740181) (lf 1008889885857398808) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426780905495) (lf 1130494775062216712) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805122822326) (lf 140753461534830) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 119309428007049) (lf 138551552704636) (lf 1153056760912593012) (lf 119309428007049)) (node (lf 516157) (lf 954857684640038942) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 972862741193359374) (lf 6241820749) (lf 6241820749)) (node (lf 3244301) (lf 738667307924226060) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 9003056020057410568204) (lf 1106053)) (node (lf 2080579601) (lf 819750800632234030) (lf 2080579601) (lf 2080579601)) (node (lf 2056363) (lf 1008905279020367902) (lf 2056363) (lf 2056363)) (node (lf 778319) (lf 891797948303196180) (lf 778319) (lf 778319))) (node (node (lf 1188963496839159812) (lf 3539285) (lf 738672805482364950) (lf 1188963496839159812)) (node (lf 128105521160357) (lf 123156241973344) (lf 128105521160357) (lf 128105521160357)) (node (lf 117111747289221) (lf 1135019267558703180) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257863) (lf 1130533259983028262) (lf 15638257863) (lf 15638257863))) (node (node (lf 96216999387271) (lf 79169333739536) (lf 1153055656166457382) (lf 96216999387271)) (node (lf 855780147877691534) (lf 7822230214356251344912) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15034056848) (lf 1008905279020580916) (lf 15034056848) (lf 15034056848)) (node (lf 62129856913457) (lf 1130531063107223622) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 47832446984211) (lf 105557613084702) (lf 8707836089169320017990) (lf 47832446984211)) (node (lf 30239992635415) (lf 7084360455804573614104) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 1130538755527983112) (lf 1777753) (lf 1777753)) (node (lf 1711436585662906428) (lf 8707502788712033533960) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 872488965) (lf 3178801) (lf 972855590743572494) (lf 872488965)) (node (lf 319523) (lf 963869287243235380) (lf 319523) (lf 319523)) (node (lf 16980123837) (lf 105560632983582) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 747682760361295894) (lf 1892581) (lf 1892581))) (node (node (lf 11342651529) (lf 3473761) (lf 1153030366324899862) (lf 11342651529)) (node (lf 15772000427) (lf 7895891089861657165840) (lf 15772000427) (lf 15772000427)) (node (lf 14564253833) (lf 783720900679024684) (lf 14564253833) (lf 14564253833)) (node (lf 7449976939) (lf 138003205521456) (lf 7449976939) (lf 7449976939))) (node (node (lf 3288473613) (lf 918841536031588368) (lf 1071975465952673840) (lf 3288473613)) (node (lf 11216124826914795126800) (lf 864770300809052176) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 64327403610181) (lf 1008911876090347584) (lf 64327403610181) (lf 64327403610181)) (node (lf 9224480056519836713138) (lf 1130534362850115672) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1253401) (lf 10939662366) (lf 9076843038133824847960) (lf 1253401)) (node (lf 7010591510958326464662) (lf 963853888912998424) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622493337) (lf 1130511268005314572) (lf 123709622493337) (lf 123709622493337)) (node (lf 141304224555201) (lf 8781397851398063046664) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11074183301) (lf 3506491) (lf 9076770939857856561166) (lf 11074183301)) (node (lf 125905424130181) (lf 918839882200670272) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575599) (lf 1008923970718318622) (lf 12953575599) (lf 12953575599)) (node (lf 7315726437) (lf 1130537656955863062) (lf 7315726437) (lf 7315726437))) (node (node (lf 5167521805) (lf 3244399) (lf 891802890870849572) (lf 5167521805)) (node (lf 90673421238059478307651596) (lf 1134986279256309776) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5302214667) (lf 918828889500385324) (lf 5302214667) (lf 5302214667)) (node (lf 110016824868412175078228012) (lf 1130512370469748792) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14161207443) (lf 92369916723224) (lf 7305793459875714990136) (lf 14161207443)) (node (lf 64325255864371) (lf 1008885488885170192) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002018649834406036) (lf 1135030259722092640) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135041811574325428) (lf 140754334580840) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 5972893705) (lf 112161461657676) (lf 1153052362060709992) (lf 5972893705)) (node (lf 106115288719541) (lf 11274928158) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056415) (lf 698140415144149006) (lf 2056415) (lf 2056415)) (node (lf 3482023) (lf 1153052355618258952) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10134560903) (lf 3260743) (lf 1071938082557001748) (lf 10134560903)) (node (lf 100616656707719) (lf 1135019269370642508) (lf 100616656707719) (lf 100616656707719)) (node (lf 614467) (lf 95668786544686) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 1107975678689460260) (lf 16443547845) (lf 16443547845))) (node (node (lf 918828891648401546) (lf 3391869) (lf 9076861023945032040484) (lf 918828891648401546)) (node (lf 26941189316623) (lf 7527046280379342618640) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886822541) (lf 8265060175009817395246) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211023) (lf 1130522266879852612) (lf 7584211023) (lf 7584211023))) (node (node (lf 99516071190661) (lf 89620399128600) (lf 1153049060304551992) (lf 99516071190661)) (node (lf 134702591025317) (lf 810740302104395800) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215052822) (lf 1130504670667014152) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986913337) (lf 140754334679156) (lf 7986913337) (lf 7986913337))) (node (node (lf 7969822186296669536392) (lf 810742495423397932) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 516139) (lf 1135001672419213342) (lf 516139) (lf 516139)) (node (lf 761933) (lf 1071941932995690510) (lf 761933) (lf 761933)) (node (lf 3195157) (lf 9002749775282748817420) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 9076870017950147264524) (lf 1597573)) (node (lf 6509813777) (lf 107214061289518) (lf 6509813777) (lf 6509813777)) (node (lf 4362575925) (lf 918834384642424862) (lf 4362575925) (lf 4362575925)) (node (lf 15034212566) (lf 1044920335634071572) (lf 15034212566) (lf 15034212566))) (node (node (lf 92919001325703) (lf 3490135) (lf 1153012774138593302) (lf 92919001325703)) (node (lf 1044936279962468516) (lf 1135030264486920288) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12027736550504384708614) (lf 963886879764824148) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911015) (lf 1130537658029604902) (lf 16040911015) (lf 16040911015))) (node (node (lf 95667176464522) (lf 774708755769425936) (lf 1062950674377408560) (lf 95667176464522)) (node (lf 1071961176664227982) (lf 9297969740255699828752) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430150867) (lf 1008905280094470196) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792662171696) (lf 1130534361642156102) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 84023517438318590189256710) (lf 112163272884254) (lf 1153040265150922822) (lf 84023517438318590189256710)) (node (lf 93696104730989123407855638) (lf 7896026202248525037592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401625) (lf 698139315498287116) (lf 5973401625) (lf 5973401625)) (node (lf 141304224719069) (lf 5534689829625983565832) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 2483134469) (lf 3326257) (lf 140747018207246) (lf 2483134469)) (node (lf 1466531) (lf 98966986162228) (lf 1466531) (lf 1466531)) (node (lf 1564735) (lf 1008918473160097822) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 1130504671606538262) (lf 1876131) (lf 1876131))) (node (node (lf 9814001136676590682123) (lf 3162467) (lf 1153040261929697302) (lf 9814001136676590682123)) (node (lf 1417261) (lf 92368640655376) (lf 1417261) (lf 1417261)) (node (lf 1613961) (lf 8264952087519248678956) (lf 1613961) (lf 1613961)) (node (lf 15906726059) (lf 138004547862576) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731956873) (lf 1008895936393117712) (lf 1071984262045827120) (lf 9731956873)) (node (lf 3691421747) (lf 8265060158517142978576) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632900) (lf 8265105220901695832128) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566517) (lf 1130538760896692312) (lf 8389566517) (lf 8389566517))) (node (node (lf 1677910025) (lf 138546787147806) (lf 9076861052532334362712) (lf 1677910025)) (node (lf 9076653869361651826838) (lf 8265105198911463276568) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778333) (lf 1130522263121756172) (lf 778333) (lf 778333)) (node (lf 141304157438144) (lf 1071931485487235080) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1105927) (lf 3408193) (lf 9003083042754686468110) (lf 1105927)) (node (lf 8412490009117514285188) (lf 1008913531800387648) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362543153) (lf 1135030259721961502) (lf 4362543153) (lf 4362543153)) (node (lf 7315693637) (lf 137999715532836) (lf 7315693637) (lf 7315693637))) (node (node (lf 5167751181) (lf 3457393) (lf 1071946878650023972) (lf 5167751181)) (node (lf 130304812884133) (lf 819747500822282256) (lf 130304812884133) (lf 130304812884133)) (node (lf 1053954476615417994) (lf 8265105209906579554348) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307497500845) (lf 1062950677531951160) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1677893651) (lf 810737553325326360) (lf 8781541992974418231352) (lf 1677893651)) (node (lf 64325255864357) (lf 774702701744472088) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 1130481580922486792) (lf 1761367) (lf 1761367)) (node (lf 974903) (lf 1130537662727225452) (lf 974903) (lf 974903))) (node (node (lf 101715094462613) (lf 13087604814) (lf 9003083094431732973676) (lf 101715094462613)) (node (lf 106115288719513) (lf 11275206686) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728667) (lf 1130494775464869902) (lf 1728667) (lf 1728667)) (node (lf 3178761) (lf 7969633027961332547596) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3375437) (lf 7305739396888977145876) (lf 11208351879)) (node (lf 6715398561535624495238) (lf 123158389325902) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663171) (lf 954862088324022324) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 91269867372582) (lf 1892455) (lf 1892455))) (node (node (lf 25840603766799) (lf 3506557) (lf 828753594659766310) (lf 25840603766799)) (node (lf 25841409253391) (lf 774698308261478416) (lf 25841409253391) (lf 25841409253391)) (node (lf 61029271330887) (lf 1135002771931119662) (lf 61029271330887) (lf 61029271330887)) (node (lf 7449927759) (lf 1130533261996294212) (lf 7449927759) (lf 7449927759))) (node (node (lf 810731505810817156) (lf 13087604766) (lf 1153051259327840312) (lf 810731505810817156)) (node (lf 134702322458773) (lf 1008898685709058072) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116164807) (lf 1130512367248523272) (lf 135804116164807) (lf 135804116164807)) (node (lf 7852597337) (lf 5534653800828964536328) (lf 7852597337) (lf 7852597337))) (node (node (lf 1269899) (lf 918828892922937388) (lf 1269899) (lf 1269899)) (node (lf 1548467) (lf 95662746484766) (lf 1548467) (lf 1548467)) (node (lf 16980386013) (lf 1130538755930636302) (lf 16980386013) (lf 16980386013)) (node (lf 3375389) (lf 1098955282677366796) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597575) (lf 3375405) (lf 7305586271203111387150) (lf 1597575)) (node (lf 794649) (lf 95668451278894) (lf 794649) (lf 794649)) (node (lf 4094074925) (lf 1008906378532012062) (lf 4094074925) (lf 4094074925)) (node (lf 15101321433) (lf 1071941933398343700) (lf 15101321433) (lf 15101321433))) (node (node (lf 92918464454789) (lf 3359067) (lf 1107967979624464406) (lf 92918464454789)) (node (lf 1044936279962452104) (lf 756688309945827344) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1035945575395639430) (lf 1008923975550238806) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266164902) (lf 140754334040102) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9346855575561) (lf 810737552788455440) (lf 140749836845104) (lf 9346855575561)) (node (lf 62125695688749) (lf 8264961079325340647440) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134419) (lf 8265060179407863906358) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 1130538759688732742) (lf 7986913395) (lf 7986913395))) (node (node (lf 118207768879239) (lf 116559171977246) (lf 9076843028238220197958) (lf 118207768879239)) (node (lf 101717107859607) (lf 7822284261949826400280) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691792317210438565912) (lf 738675560435449868) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 9445872513900345000124) (lf 1153002877594271752) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630814725) (lf 3522869) (lf 9002839848374808018958) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 954863187500105782) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 532543) (lf 117653516173342) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 1130512368188047382) (lf 1892515) (lf 1892515))) (node (node (lf 11476787339) (lf 3228009) (lf 1153051257046138902) (lf 11476787339)) (node (lf 59926403964965) (lf 819734300642754576) (lf 59926403964965) (lf 59926403964965)) (node (lf 1908953) (lf 7527091331768779194412) (lf 1908953) (lf 1908953)) (node (lf 9224444023324234301610) (lf 138005084799024) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1543675923) (lf 79172353941520) (lf 1099008059235991600) (lf 1543675923)) (node (lf 12148170899) (lf 1134986279256702992) (lf 12148170899) (lf 12148170899)) (node (lf 134704470319253) (lf 9298167931624653324364) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664576181) (lf 1130533264412213352) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 48929945346057) (lf 95668787241006) (lf 1153052360986968152) (lf 48929945346057)) (node (lf 31339772813337) (lf 9298167903037351002136) (lf 31339772813337) (lf 31339772813337)) (node (lf 778315) (lf 1071941932861472780) (lf 778315) (lf 778315)) (node (lf 3187075) (lf 7969822176946659196936) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 3195205) (lf 7969669061156398088212) (lf 4764803079)) (node (lf 10846928735012479320070) (lf 112155421147203) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 106115624304824) (lf 918828893258481708) (lf 106115624304824) (lf 106115624304824)) (node (lf 6778560549) (lf 1130512369127571492) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552835723) (lf 3252619) (lf 7305739405685070168100) (lf 112711552835723)) (node (lf 1062944631225090188) (lf 963862688898400272) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12249124504285601153092) (lf 8264952088618760306734) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1067481769849749676) (lf 1098979474550980664) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5704458261) (lf 83568118751256) (lf 8781623057767711047736) (lf 5704458261)) (node (lf 93091568025198314593337380) (lf 918817891967811608) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426915254295) (lf 1130485978969063432) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805928259798) (lf 1099009161364930670) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 119309428007063) (lf 123158389915744) (lf 1153055660864077932) (lf 119309428007063)) (node (lf 101716973658265) (lf 819749693805658142) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510321749) (lf 882790748645785614) (lf 6510321749) (lf 6510321749)) (node (lf 3293449) (lf 8707529812508821061644) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13356032135) (lf 3359055) (lf 7969885233938512265236) (lf 13356032135)) (node (lf 8486322024707295297670) (lf 138546787237955) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412128261) (lf 1008906383364194358) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047274535) (lf 1130511269750145062) (lf 7047274535) (lf 7047274535))) (node (node (lf 43433863536651) (lf 3408255) (lf 7969885243834116915238) (lf 43433863536651)) (node (lf 91277957943850287122169894) (lf 783705505234534416) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322848423038629232654) (lf 963865985285799982) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16040935654) (lf 1130537660042870852) (lf 16040935654) (lf 16040935654))) (node (node (lf 954862087049461892) (lf 95662008287262) (lf 1153055657374416952) (lf 954862087049461892)) (node (lf 9002839869819446395028) (lf 7895981166252251250712) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653068439) (lf 1130531058946473992) (lf 135804653068439) (lf 135804653068439)) (node (lf 1693418338862825560) (lf 8707493781512778776584) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 761869) (lf 954857689941966892) (lf 761869) (lf 761869)) (node (lf 1564851) (lf 95665028186142) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 747682760227078164) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 8707691942095406694412) (lf 3522845) (lf 3522845)))))))
set_option maxRecDepth 524288 in
private def p37915 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x403e824877b20a13f663be8fd8a01321e447888809187214c4614821a6c22082802d00f20121de4802500f8efa1dec80750018eee400211fc22d006e0b1c11f536d8e4649229b5c14702f94da605c811081db02e40765367828e02e401553658f0a1ed23b3c7230e991d8e3b1863b0ecd4d8e36c87b0a5f711242149225066e0fcc97d88eca6c323c447f535f846609fe34d827ea6bb086c1048b68a6b7113c94953598de24b6a9abc40105b94d5623985f30bea12429a6c22326994d4e483885187e6216c4285351872e4d3e480884591ce21129a6c21b04122d9a9a5c7610ebe0eb42c25349874616129a3c44f0e011f0e11187c2a68b088410d820916b94d0e05c80eaa68307dc07552d18172044a1b3c36702ed444e88992d0a67f08d4156802aa627017c989533da3da0f840bb533b8716099299cc44f08bd4cde1738702a66b1a248e0c46d0929458e8e087790eee458a8e0d17d0efa4702999c6950dfd4cc6236806b092d4cbe19e8412a65b077c0d2515b8ede1db48ad532b83ca05e2994c3fb081a0b6a993c05102f14c9611986970c954c8e02e805f22014c86132931f8e0a1f5a98ec2e702312c5e98e8b170e6a2c3a98ec7370e722d1a98dc089101b203498cc8eb0fb120ce46f8832a62f1a9c13193158e0a22ea417c8e9105d4c4e236849526230224987c86911d21f5a47dc8fb11fa2222986c20d156d4c2e00d802102254c26155830e911b239c4465307965e4c161058acca607192c3c387290bb94c061058ab6a5ff2d3c1048c54a5fb1a2c35652fb91fa212297cc43b08b1239647987830f9b1f3447252f788d6121297ac8e910d14bce116823e974b088410d8ba4a5e32a741058aa6a5df080c55b52ed861e1c0a975c26b0e054ba69748d5d03623562974c1c3036e37e2392c7870e494b9e3f3880ea5cb071c2988bb48e4b1c942ee403b86aa195401d8240a5c71d143cf52e1828e05e2079c4cb0bc21382077c0ef002203ca3a0c7410e7a192a96fc7550f494b7621386cb0f214b6e2f686c523f54b6693b88048f87086c1108ba28f4317f43d041818f0a1e7c3d087230cd2192a0bdc17b00260602234c231008a19c41b7828d04b1119e23483f508cd1f0600687c30f814b5e05e84e701d9127e03e849ea5ab47c4455449f88ea160434c849ea5a7160496352d1a25644543ba913aa2274b44889877322654b463be877122394b3e119839f051209f2966c655047d4b2e1d98587067a4b2628b817ea58f0eb495652c58cc61ab2961c69925831c8c1d18764868b0d1420952bf867a0ec295ec0510a9205f295dc433086a096a95cc1470351414e95c9053209e1df482052b9a57241243b99038a5731dd43b8903a908f234442352b788e608c4029802aa56b145c2ee47ef91d61fba959cdf11bde1772958d2af117921964548864a55f23ac40652ad8e461d92955c1471027013c1bb817c8f931f2440940c583ee031244ec8d111394aa60608112a54f1a5434e8310a54b091c01552a38be2179466d52a18c0e1844669520f804206b2441d20f11054a7e35986fea53b1a6c13e529b846609fa94cc147034521fe43f88fd11554a5e0b5817100554a563208748a5270aac18a52918bf21532947c699251b11d424f528b88ea1a7424f528984661a7413f486190c21f9e46f87e6a50f23f443f47f191a21fc2464c8df119120fe39187468fa71f4c41f52858f0a1e82941c8eb10bd4a0634e827c8013002400086570d9a121446488df10c1224647e8890a4ff1fe445647cf8f9e220a93ec8f1104149ee8fb88aca4f3224447e88ec912f22cc44b52778f9a225293ac86511522042939c5fd09e149c6216922aa4df217c475889aa4db20f447387faa4d70aac910526983ee044a933c73708461e3a932c6b30db9498e1dd845ea4c3490c38b525f907a239c479525d8d26494c3b0525b8d261bfa92cc8fb11fa20e292bc2ab062149563178760a4a718ec928c6410dfd493e31786310dfd49363079206a4971f4447b52498d261d82923c6ef2472491638c924391f623f446952418dde215c36388f50e2e235e3e788d690af109442b523fa3e223b291ec8ff247747dc91252398c1e1bbc3d25237885a117a912c421244948d6216923387c2117a918c3dd0ff948be2038318a45b08d411b8412a4570aac170522989a61772913c785086a1b643d152258be21cdc3c747f991e21fe2911c4ed05b94886122843105b520ee478883aa43f11dc23c85dca43b164c289853aa3f3123c015471ba3f21c6a477c6c7059d215e2f886c70f211f5619e82ab0862104a3e5d1f710ad16ee21386c70e2e234c46a87d50f9621fc47787910b6e16ea90dc337072d48661ec81f0a42f17c43c7521582e607ca383c80b0e0b23a440a41198e0a18e43834117822e006408c5213920e116442cc7d310b120b63e9882ca4231bc43ab87a6916f1bbc30787570f491efe3df88b70c59483e46c8902a41b1eac181890310572364415520b8de2482630987aaa40f1bbc3d5520582e607b2901c6f305461c5c900c30311a6209e47e8826a3ff051c01551fd8a2e153a8fdc7170f2247e646a91f791e223ba8fac06d0225200647e8800a3e72414403c8b3100d47c647e88faa3df0fdc1d845bb8b7614028f6c3db0ffb10ac22f47d18fa21ff28f5c0af03e547a635f840d0bb9) (ReplayFast.packedGroup 6 0x1c9690f872491cf1a6c9a548df863e480a0cbc069032d1fd602e87f4892b19fc24a48dd8c9e4fb246cc681273523163c491e89173109c47748b380b24ffa366c70d0d9922c602e93a0915311cc9c048a780d64ef2452c46d26f90d9e0a4836691471dac8ad48a1845a4b3244fc78525c5216e30592de848708b4121423d845a08f2120c22d048112062358480890711ac2414267845e099a12fc22f04bd125e236849684c708bc1314261845e098224cc46d09311ffe42d87fe909b22cc426414591660512442c8b3116121f6459888490a722cc43e483790a620da3f0c8530fc11f1e45487c690e322a4438487b91b221ea41ec8e710791ac647886b0909723c442547c591e21f1243cc8f110f1213e47e884e908323f442044d191be1342404c8df10111f9647587e48f7b23a43de472191ba1c82358c8c50d6118b645c862c8b83228c2e04875914a1702427c89f0b81213645385c0909722842e044d190ea13421f9c84f07e51fb642683f28f8b212c1f941458fda0512006c7c500191ef63de800c8f8f1f1c00653858f2a19a49c253db80ca4f6a9d1c06b27454dc61189370847f196411f533580d64cd23d0c7850f4148de2279236a57708c495d415383ea054a397c7870e5d09ee119827a84f308cc13c44d788ee135a12dc23104b50966118825884ab08c412a42578462095a13bc23304ed124623984908d7f1e2435f479f8f0a1e7a1a3c237068d148e23c852284a708c412947a38f0a1e8a90bc429242d4a7603d929ca59f01ec967528980fe4a22913c5fd244d507620384010761506e28b8582a5871604961538f86d2104a172c147271d0b7e16f83f905c94c5e2e083f3262e229a977c12925dd506601e937ea82f1acc36d47d588a21f5298bc8b3109d4c561a4817c912b01c414387e290d3080c5aa481d90a6207242fc5c50b0514ce349875e892b08bc178870f262d121e98a86a6890b00f423688bd117623ac474885f10d212142438497092a14cc29586090996170444a856ca53b08cc1d6929ca82b08cc1d0869b04f11f8e11987e2911723c4445537f88d6194c9bf540588da5012a09c69b07424ab2392c7250bba053c291528b80fe4a2a9b7c14b0bb9151e2a3936ea82311ac2434265845e09929e4c22f0cfe4f22a07c433082550361d18762a73708bc9ed82fd2735502e3499360a813047c044427f80f608cc1d6827ea75719a49d5540184665002a03c0310396022aa02c55d092d4e1e1179386835708cc1d081aaa807170444ac89511ce228aa00c39f03554ffe33f93a0a7fb01e494653fb8ca619e438786a6a76b04b404453af8e4619bc9da47e38d364eba05bc501016e220447887e2a7f31a6c3af53f78d6a17729fac13101114fce35993f18f2a1b6a461c7e111861a9a9f7c8c30fc14fb638886a6a7d74c64045457da63e02122bbc57d0aed4fa62fc854e918f23ac46347e991d21fa2467c8df119d1b36162865709ba1b329f3c815065d4f96010811a866308bc19853e3858a137406c419580160652424c8fd10920fca9f0c22f024e0bbc046931f04bd4f460dd93d0827f04fc0da81678a6200f40b353a1845e4e829efc13101194f76330808ea7b71a0427d91c0a7b31c8c3b053d789b24d0a9eac2330355155602180b08aa315442e28554a78f01ac9e3486d885a0b6a3f5c7eb10d94f4e33192fca7a30194236855d0406125c0cb886d00161fae46f87eb020d4a06085928110d94f3e331882f8d1a1ab22e6c5d30b9a160a198c263066220564178814a79b06843af53cb889a0ebc1fb845e8fe723a43f953c9871209929e3d397271a4cee117933a8d9b1abc36653c586e205ea9e1c0b9023a04529e0c63d0c7e00aa9dfc2e702294ef6236839326fa4e8c9c6d38d10e115de2bb85dca777017c9cb53b98f2a1eca1d3c3a70756104a9dbc1cf011909f6119827ca76b15241b8874ca767008407853b1845e017499dc6872675023e35986de811b0234000808ea75f0e8413e53ad88d600d424352b983ae4ae29c1d3830db54eae39187950e8d4ea61598412a6334c6442f53a7806a162a9d2c7230ebd4e8e117868904c94b3e34892cea64308bc0de8389264202329d0c2ef04c54e7e236822f0d12099424b83850aae1d929cec2e702354e6e438938d04c54e6602492e0a72f11b4342855b092d4e562ab8762a72721a40de88e90fae022a9c8d28310d54e3e1b8817ca71b22a440d53898d264e24924538b8d261da49c4c6410e114e1e1788262a70b1b749c1c6410e8d162e235865b0a5e121a2c4c5890b96162a9c0c7230cde192a9bfc531090d0e0e1c9874e832f11b424b8197070621ba9bec6850ace125a3efc08b076f22a43ef43b5876a0ffc1db537b80c2080c0cb403b845a00ea3a7c22f0e9d4de640c928191be1faa468c013001e068a3fac22f04c64c7c045474f8cfe019c132438391a21fd21bfc38307ee0dfa0d5c07f2501069e0d5801b034d1d2e0a381768dcb1d3c319874a8dc31b9431886e0a6ef1304314537591ea208e46c88229a6b1cdc39c8d34a6e70a8c18153718ce6096a9b7c53d0bb916ee19485baa6c31acc3805051817203a281dc7230e91403e391866f0e91401622883aea00319240154ffda01e40ea7fdd0051ff640047fe50498c5e18c4380503ba07240ec3bb903ea01f403c3be87792099)) (q (ReplayFast.packedGroup 6 0xac8a084730e1e4b348c354b5a3b204247e4805f294e472433c94b1238213dc279849723ba52d4a5cc777236d52d6a5391c923ba194406394b5117a4a0ca5294b78966461aa5ad4a72392477432891d90cf21a9ca59c70f228152c60848fc900be21cc3f094ab295f0224a56c131228152aea5391c902123f240198035006243bc8c3908b0ce613ac24881c1896615240e054a782123f248a08131294d03b632f92f725e6136415b80eca94f529ca54c4b5230d529e8ec84a923461a040848fc900be450401a9313011213cc27b87d90fae4a0c957870525ea4e1c24b9105294243bc32f9473294b504497b85e70a26528e271887b10e952863488285293f199c356549da1de012ca3ac28528e94e1e3419386a9370a3c333949986da0962a4bc683116152461ab9490a92b04240448fc8a927197c97b54858d0600bc08f9484a9231974120548f839e022aa46c33d0765522e25491a2a91314c493a548782123f24016803304ae43baa42c2fd2907022498f8262a90304247e481cb095a46daa3fc69d04f551f6017811f28ef0164a3b547b821206dc7e454798d221ab2a3bd3db261e021a084c4c102110cce22b8332a8e700dc16092f2a8af00f41aa8240954b019c1c482648b8322342e047e78ce20962084c4ab0211186e2e1858685e705cc8fe42eb8336054a172c66704ad07fe22791ec8383515c8db4109a3460424877804505ca46dc05680ab038204e426191c903fe095c338945683ff19f48c39013007204248778045236e07fc12c867123ba162c42e92f5280a42f40fc874b211507fe809810921de46dc21882e1080207fc1b6947683ff45048ba845f03a2115c5b841c1897a472408490ef236e1ddc8ee877d08d245d20cad2af028322f43534109896e0422030c0610fd21fcc0ca81068213461c8db8109211614c4172803f228249d41609472821305040f0810882832a9485e823905ca46dc8a0813920260b7c16081bb015a2db2084caa5217a461c01f865f08d608b4172811d236e45048ba81c1026e04e482a901300c202d410182c108ae4bcc405880f0fd21ef43f388090212041c0a1814101b208ac26582f305d607fc0fe861b262d2a968c382e5154a51ce09c9012a8e300fc32f945906aa4efe43387c904812a968a08aa5007e197c8db82c125e6204443294592822422c29292e183aa4b82552c23905ca46dc8a080430082027c04e908b20260b7c16081c716d90b968db8aa50956468c9df82e509864722a30c06b0d124e1aa2cc53128210b96877946105ca5162a30d141005a011c0218041230e422c809853128a30b0493a42e583b619f48a09465050e4414035877723ba51449eb85250a620b9484553d7807e195493a941110ba4a0c38288bd04c60c7c35353bf954a46dc02284c323921df48ba828d28c92a96a3d8aa5236e42f42ae905500c2450426191c90cfa125c439881d277e4e8488253bfa17a415426191c928e60a1ca2c4aa5954a404c85e91b700da4efc88280670956468c2ae8689092e21cc40e936905ce098a9dfd47b00da4efc47791d9154a404c02090bd236e3d6c7ac80690aba1a0424b886b10e24a0c4609461239212f4a3a918721de197c01f93d725ed51868ec91410e1e4b34a28c4b7230d4efe5529013217a46dc9df9105050e0a2ca3053bfa8f6019c05c806d0aba1a2424b8873103a4efa93ac65f25e649d4a084aa5a8f646dc85e8aa528a2124c2ae858915bd51460979140954b51c482a91b7228204bc057806d217a4504a3c9105154a45d4146829321de472401b82c11142202ca28947b8956468a552c3bb03820e241da8aa4a8f3031c8a08287050645d487782df03820b0455047eb8fd6125aa38d0bd28e202bca39547783f2422aa3ac6910cce09f413d82590faa095aa39d2ef228151c68a08123217a46dc25591a30b1215740dd8aaea8df19cc12c546d885a117ca35c40105c151a69a987a6a8cf19cc12b546580de076c0585463808a094aa30d4592391517e31391e0a8bb1de48ee545b8efa46daa2cc77d22e94c5601f94110482149498a54578eee4772a2ac7d90fae4abc382824125e6098c132841f06a20a8c22087c510860e5aa29c05d280d5146344806b045e11b438292f5289e4e8c24b80b3031e1ef2a27c68900d61c149dfd3bf04c551361868697253523be18688eea80b01a4a0252c78d364b1aa25c3d708bd51262268460a50301949ed82f52501511e19e8378a88b1a6c13d5443a5064bdaa20c2b30c9550fe3cc86e4a87b1524248543b8c721b6aa1cc5250b6950de345936090c3195c05a8039058a036443092f6a86b172c2a65433a49e4bf2a18c68b285f1984356542d83fa07fc98b53c980ce4f22a15c3710a9550a634a928ca84f17cc2a65425831a1f02a11c1c1071a157c5cb48a98d6622a2a10c16d02a514ce3918532a83f196ca0853ff84ca4e3424b53eda1a2157c86d53bd8ca61252085c2ef02154e7e2989378a7371a349d253919642064c5a553818c564bda9bed391092d437e87390e50efa437a72fce5d1cbe17729bcd2cd0ca600f445e928328214d2e33e91c0a5c7018c9ff52df8cfe098a966c6530d4d480e99a91e9a71a4e8a478c8f12669456e929853291fb1a2c94f410b82164de413148f190e6207413148ef8d2e09ea475cba304162d9a474c06b273d) (q (ReplayFast.packedGroup 6 0x422c0a383a520260c1ca3943a5874a01248c3865f2629018600591c900c2121209ec00b239252a40d7800b239204247e490552282049c02c8485006a3d6c8ee865b027a45d4a4390ef010a1f6494192af04820d6c84581e50b1646daa43c28928eb199c97e413d82123f2401a8485292a1f64957949102793d6e0d7800b239241548a09475050a43bc18581091f9200d482a80592282049c0d784850016472404387d925064abca3a828521de197c97b84d927a245d4a39901325e60adc1aa908b1eb6012400c80f0a8eb4f4c24253d18cc60a2497e53b3850a09627adc00b23923d6c7ac93b30cbe52729d9c34902123f2401a905500b2450409381af0016472404387d9255e4a0c7ad8f5928224bdc29284d927a246dca2c908b009251d487792f3056e4ecc0bf53d180164af625f91c896e304247e480350a4a50423f9c727068d0e96024854902fd0c2e0848fc90066049c02c80850fb24abc12083078cbe52a209ed0ef00c3199c14292fc801704247e490552282049c24286971eb63d64005813d035e02343ec87d70fba4a0c4238b7104f609f4173830b060e0e143f992bd230e194ca08852500c242f440483a522ea104c22b83cd06921ce48f0943f23b94dee024817ea57b121434b827b05ce04247e48127090a1a5c25091a3096619f48db877d27a245d440490bc8fe7121434b81091f923d6c7ac802d006600d487791870ce6521c3f9825896e304247e4914120aa049c09e81af011a1f5c97a807f00f6468c85e867d280a46dc5b88035296d2dc682a807f234619f40848fc900b24504093813d035e02343eb92f5238213d424b860900f642f4a0291b70fb24a0c25991870ca6534c97b48138c4e143a3f9c27b0faa09f209ec00b02123f2424286971eb63d643f9908b102643bc09e807b101209ec13e917506160c1c1d281c9082604247e490552282049c54f813b08ae012c16a8b710856094a409c1091f92415402c9141024e1fcc845803101121f64957800b090a1a5c01d9175027a202603d839f04f91fce00581091f92450482a8127090a1a5c02c8f5b1eb204f403d814704f609f41858307073e0e94209917506e643bc01986550fe602243ec9283255e4c54a488241230e47741a492bc86e7013c1b9874a8fe704247e480492026533c40883b7281108ae027867106ee096209ed0bd001604247e49055036e21a2005c1091f92450482a8127090a1a5c02c94b5234601fca6a9187006a02243ec87d725064abc3f9928d0aae129c8db937f0b16422c8ee800b045604f40a390bd037e4dea115c65302123f2401a94110a4a204c87794cf262a0124809400ba9aa461c32984850d2e52d48d1807f02123f2401a905500b2450409380890fb24a0ca0884a7236e4a342ab937f21161f5c3f487f3001616640d781091f92016409380890fb620243ec92af0efa45d414081d721de42f44508203064e08aa005c4850d2e04247e480590b361df42cc917529ae075c1ec90bd25364dec10182e70016041aa6bcab30a1a2ef2a6ad4b50942468aa2dd1750946516aa5ad4b5236e52dca5a91b70cfa04247e4914120aa049c02c80350ca6022498987d90fae13d427c928325ea4bdc24b94d389b252f406391e129a3189c09d850ea96b19f40848fc9228241540938059296a1f643eb928325ea125ca689187006a194c2c99410a9a304247e4867d20aa01648a08127296a1f5c97a9405217a01ec24b85570fb24abc236877d22ea0a041cf90ef045a00cc45094cf056e404c02684eb29a204f40d654d18f8202cc07854b582123f24044808d0066074ca5a90eea99f1954a3954cd8ce6014c24854cb889a48c2a62d28d0ae6516a030c20300c152ce33e803329571954a6154a7806a022a8ecc4850efa46dc38185450c8218c43a64485a3b2529c8e48485202652ac87791412963195433c870f032a51caa04c02f00b25022a55d1d9294e4724a5994b1236e52ac1db88c1298952c6a5587d70e0a47640848fc92962441402e9387228152c6a5894ab076e23048ec94a7239219e496686a7230e1934328877d00a647748ba836f05020962a64c281280152ae242901302123f24a64812b00be52ac04654c982123f242429013005e531e0958088a98b4764a5391c90cf24b34a5b54c391860222a60c4d925ed52ae8d181091f92073c2dac4a7236d1216a5581091f92530482a8059090a04940444485890a468c8ec94a7239219e41db88c122821c3c96685b4a98312148d18079297f04d496854bb8212070c7e454b5850245d2a56c109295a3f222dac4a1230d12168ec94a7239219e40848fc9090a04742da9313295700b4a5545b589f604d482a448582123f2402f91d9294e472433c85b5005a013402491872116194ca5886a726f2230429883b7090a06cc04554b1a94e4724a5991d88b6b04247e491d9294e472433c85b520aa13eca558125262516d60848fc90b6a00d4a5a45b5a3b204247e4805f294e472433c94b1238213dc2798497018e16d484581c301161f6494194bd296b461ca2fc4eb268516d68ec94a7239219e40848fc900be52c424b8557238213dc27980b9018e52d4a5d91b70a8a12cc8c394bd10ce1f8404581af28be16d2a5ec653294952ee0848fc900be4764a5391c90cf2073ca02808b217a1f5c1db8075028e2304a2791050466) (ReplayFast.packedGroup 6 0x237c80950558aca43bc8e480ed050245d43bc91dd090a002c186869706ee4762477c5570aca43bc07681091f924c5ca4d90bd11de0a0482a48ef821203b4882829d27460e1495c88eea93703b40848fc9037a06248ba93a30502441298bc00b00ee01d488290bd03124e8a95ec109295e3f222b2c0ed0016042411c856500ee0a622b2d1c90aca468c95e901302123f2402f914125fb00cc096931b299d4af6084823901da002c95e84848acb08e4076800b090a042403c856520264af605c8f5b053116d600580b900f2121434a928d02123f242da90bd0ae646dc414805d220a3d6e186811a90530424a478fc88b6b04247e4805b011606fc2da4565a3921214005807902123f24019823901da450409694cf053e0a64408944d076e0e7c044805b21790dce095808c81db45040848fc9090a002c1d2910500ba0dcc877803301da02243ec92af0aca20a48099473299e197c7ad91c8905320a4005856500f2237e05c8135022920a60848fc9090a002c1d2910500ba0dcc877803301da02243eb87050fb24abc941856505ce4b7c1319141239218aca3984ad094a4bcc80991b7230e0adc05c949525ee422c26c804901e103b6242800b0aca04247e4837321de00cc1d2910500ba047425484a1094e47248c391b728ba422c41482e725be450440b812d25064abc809804901d920a60058565023a01e40848fc9022a02e409590128acb468c97e81091f920dcc8778033257a202c97988bb1052237c242800b074a441434484bf0aca472295ed1a3090a002c1d291050d1204247e4805d28f520a646f91a325fa121400583a5220a1a240848fc906e643bc019805d01ea1b9c04487d90fae4abc38292f304824e8c131841f066e110415187c510520c0c18f94b32579237e8db91a3090a002c1d291050d1204247e4837321de00cc02e80f5262e4724a569313011252cc3ec87d7255e1c1445093a325be110446f45658aca1a9a98bc48500164bf40848fc906e643bc1d29105096a461ca56852d8d1200cc02e931301121f643eb9283255e1c1497a92f728224bcc12093a304c6125c26585130a5a107c19b84410546182498b52fd86e643bc32a91c9090a193497e545ba8861f622b2c32922810dce2b281091f92121400583a5220a01741b991a30d2a4a34a2d908b04564774a4d91c9297216ac2d181091f9215cc85e867f00ba52b4990917506da05eaa5cd45b211608ac8ee81091f92121400583a5220a01741b991a3293652e48e4549b809e04247e484a5095a526c8c391b722ea00d40e994b7a7d6162aa2dc3732346121434a945b230e52dca4f91c8a96f04247e4848500160e94882805d0b6a5176018940726324dfaa2dc3732346014c33984a5094609648e491b70eee47741b7945a86e712141b994752391507e29a941ea76f155c1c293fe86e704247e4848500160e94882805d06e64edca2e908b009e08ac1b691dd04b219443399187006a022c3ec8777250646dca0881e50e722dbaa2ec373090a002c1d291050d120424a2e8fc8a8f71c1498e8262a76f121400583a5220a1a248ba81091f920dcc9db908b28bb00c498e87f4a76f08aca2e437382123f241b99055839a45d21b9c1091f920dcc1b681c321150dce0d7947b217a0dcc477d4bb21150dce2b282310016013c0a3837304b2094c31a802b267e02e4170456582123f240058075217a06dc0848fc9001601e48d188ef239212141d291050d1211b403a90bd00ba03d4373905510364e8c9db808d0fb21f5c97a9335280a125c8db85650ac6063ca5b94d7a506017411780350ca61f04a0892f7099e53562f394878a0252063e78874a76f121400583a5220a01e48d1868902123f2402e8075217a415440d826305ce047408b505582123f241db88710116501401a94b7236d23be33392fd09090e9603b88ee801704247e4905500b20e948c38035290e02243eb8705001644149db9480a93b0d2412053b780164414344867f234612a48e44b718c821d321d2c00b220a04247e4905500b252749db91b7097247241d290ef00660bec5b8808885f71954019867f00b21f643eb92af0e0a228412088b325be099419b841f05ee0bec424881f059d0e961d293b7236e150ca4e901329a713aca6653b782123f2482a812529a604249db8fc8a9a7002c88281091f9241543eb8705096a47244599140a96b0d24a54c1e502f55276005910502123f2425a91c90cfe4154a0487d70e0a22c48a0549580625162a40d3a122810e9684583a5239252048a0548796e24152a40c00b220a04247e4803120aa0164093806125c54c5609388689eb712948c343a5874a45025b8c109024a3f221d2c1091f9200c4005910520aa016409383a52902468c344886991620186030881a874b4154005910502123f24093803100b202143ec87d725061c149d0862b0d12468c25691b7094a51648c3430b8cba0d6c0428307901a090209ec04f293501861db80888017002c8e4806122ea4b3c85e81091f9206dc00591c900c245d496790bd051204f4434905480c304f400591c902123f2482a9141024e016403090ef006652543ec9283060e42f40de84b50616461c1a483550cbe422c5b8817a860f04247e481cd001647240848fc922820184877803320aa016409394950fb24abca4891dd250604f4185834906aa)))) (q (q (ReplayFast.packedGroup 6 0x19a45b8cb710dbd56163d79284ab0717b43c8558186e21d22abfc757066e4d4c3d4557d85720d72abdc39f00f64a62abcc31f29dd47663c191d90f5155de0c995758f5a47ce8f98204a4bf497c1af524baaca492c10048878be6221aab9c4e30b7e1872ab8c269062155be19b83c106bd55b63498700aad7177c2cc861caad304648e7556785460c7c16755658d9617b43c95563a3e24932ab0c5ed25b9557e1f882b906bd557626584e2aab7144c2c9856caab30c9c3649557887e5556377860f24c1554e446853aaaa309d4802554f887e1162a8cc60b2a3155363989216aa9710fc3d4544b889a512aaa4cbc10ad9538693087170b7e538446a554787aa117aaa2c3370782543aaa1c245067e0de2aa0c60521dd54fe3ab878291f7144c2c987550a7623ec3d4553d88965462a9cc0e12a71481e308844b240d54ee37887aaaa73036c0155537848a0a52447c7d3111d52e615094b8aa6b1ceca87553391da47c4a98c61321dd42f622c885523e242f2a97c6c50f9711643e58790aa5b1bbc930552b92a6137aa94c4cb09bd549e9218712aa4b0cdca87552384ba0e52a87c4232a1d2016221860d03261d641028397108a2012964c00f003618542d48585259207aaa90c0770629547e3ab87a923b21e02a8ec51b02a5546e09c82e0aa331d543d4551791da499aa8ac611020a0812a89c2db2a2319b412c550f86c220f4a86c8f30f1d542e1f0809703e1542613f829caa0f0914a8195058f2a0b72a81c24506f5540621691a2a9ff145c2c254fd82e61cc41be54fb8c2a16a431454f982e60ffc1be54f789961402a7ac5ed0d8a53ce2148790a9e305cc1be54ef8de24982a76c2e9072953ae47b88850c3953a607282e0a9cf17a493354e58eae0e5aa71c3710dc9498693087aaa9c321e427154df8d8e215c9ba82caa9bb20ac17f51b78eb60cdc8db54db885e468aa6cc88309f9534e30794c5899650b2a5dc6c109c552e611c82daa95f1bec3d554ad866e108c39b926702ba526e92f8360a91723fc8fb92669927324c37d8c74a85b1eac4418500a84b030c35e84d6a81f4d5c22f53e58eae1cd430784450f524c3e91f9216a57b17a439a878ea4a31cd490b51ff8eae47928f0d23f0f1d47763c191d98f9a24028e4c853120946de9a987aca347113c2325187889e0c5215fc2bf0f8945d63ad87a8a28347c487751058c1e43be22290bd8eae1ea2443c615110d422e20f85e701ae41560b28200a0270f8423348878b4218a213cc69104f120b641688869f9302a409d4bc1912e24124a9c85311ed23be1038bc0908f135c2ee48298cd21d2432086da8ffb11341e787fc8e4b013c12945b5889608143d481830acb1d441d944cf84d20c3a242c66704a90fce22683d708c50f3602e868901160bb69878496854f197ca3941fd80b2049c04241c18392515c406808c8213171429f8724816f01d48ff400b816e12d400540ed8d12098a059c74d0e8e0cf4a07400ba28204247e49187006a02dc00582a7234602cc03b8075220a42f434481c10fae4bd4a0280ec8383070405b81091f92022c0df80ed897e46da059c1091f9207048c38035016643bc32f814501da404a0a2d473025a4c6a076d187054e468c0848fc9006a07040058485017203b48db8829026a1f5ca278115061a4412076c4bf016d02ce8c382a7234604247e48035016e03b40e084850d16002c14292bd220a1f5c344870525ea098c24b82e705d20bb438186430166404c05c93e48167155c05b80ed050a441414791750e0a07043448265070e0e1455290bd045e08c40848fc9006a11ac0fc81fd21160fcc0278147035200ac0ec80b3236e1ef42ac8144854f12a405b41c1816e04247e4805f291502de24281091f9247242b290ef016e015c02d805d00be42f488291a329921a5ca629174816f02dc8d191c90382422c0848fc90942129ca5641c183821594877800b016e468c03c84850d2a4a348e482a722ea1df43bc91b723ba168c1bb817a854f450405b91a302123f2415383b70942461c01a80890b6a04b480942a7a39203b42b290ef0502441440d92df05ce046424241c1a39202dc8d184850d2a002c03c928d0aca43bc0848fc9035e16ac8db84a1230e00d4329808b0fb24a0c2c5941123ba1494338837724a21d3205bc56521de47240848fc9016e00d4018802f230e422c80981c129a502de0848fc9239219f4236856521de03b40058485257a1f643eb87db0e0a4bd4419849711de41540c180b725be441403b830d050245048ba877923ba19c415381e9009e0ddc098845704b60adc19642a78016254c08d8b590166509205bc2e70aca43bc8e492bd0fae4bd433e9055280a46dc382849711de1f7442380ed0016121405b910500ee51341408385228245d43bc845723ba0f34338834923c2046c00880b9017e096c17086270f3210b43dd40b7a39219f495e87d725ea125c82a85630e0a4704304846d001603d424286e7045e4e8c220838f031e1ef426782a7285a133c05b50558016472433e81091f92159487792bd0fae4bd424b8557217a1c1482a910527460e1403a91d922ea4ae484581f92026526c05c81a9256e077ca56d18728ba46daa4dd013217a002c03a802127cb04d4a27531780ea4f940d651d9821203b41dd829ca0ab002c242830d20aa422c005807503f2) (ReplayFast.packedGroup 6 0x374a462c71d01aa1bf44bd95d90e1a08fc40788c9106632ac36681f7118a046c6ef48c581aa01440fb811b03f2373238eca1307f6103417080d50dfa25ecaec85c90ba2176c2eb88c5005a367c6a8865925e6202c38295d30e3a368402e93868e3b1abc3868d9f0cb200b497992af117a202c1168015002e0fec20495db1b721a441448da913de36b423595e30f7e1c7432586631b860dec1ab8cb8abc71a04653c4a91b6127be6d48d9f045a005400b83fb081201443328d9706f2192c1aa871d13de329c37c87beabb719e435355d387f6103417081f72c0a316a509c3fb081a0b8406a86fd12f657645098d9f0cb21c3401692f3101e20ccae98d9505ea2f6c104832eaba707dcaf34a138b92176c06a804709e20fec20682e10dfa25ec38695d903ee284c11f880f119220cc3668cab2bce377a655c2f502460cba509c04703ee396c26e8cab18be0bd404f81111ba525ee73586591b7e00b411f8811076e21944bd804700a2361470f85db0ba217242eb81f7038607f44fac11b256525ee6df802d1df2233e26e92f68dfb035402786fd1b7e07e470f46fd83ee07d495b80d5009e01141fd840d05c21abc38688cf12f636b46a88d970cae1bf46d0827b0cee1a44ae98db892f70b143868c66919f1c34027804503ee07d495b802d119e0b144bd8d711c1604b44fa8e7d102b0bc4341805d065e205413149f583ee07d495b8281050a3b2477881c90cf223749f7837292f7137432b88cb8d9a232c48cc86525ed233e38686af009e01140fb81f5256e36b46a88d970cae1bf46d082851b7219e4ae946fd83ee0bc4341805d04c6205c40c9283119e525437e8db50236365427d84a71b6103561fd840d05c2176c0fa84030b9207dcaf980d5046208e495b95f52bfa00ac278891912f60b14aed8dbf1b420c4438682f1144125ee23a85c90bb613c420684031b7a3d4477a8f1112f60c4474682f101ae284a4bdc68100720a0c1428d811e7a04b402f80890e1e4fbc966491987f6103417080d503ee07d4118802b0c6a096cafa840313ea25ea06ad5f307f6103417081f5080607dcaff95fb2bb257bcaf18311046600ac06a89191b7e1c34504491989ba582206ad5d91b7a399c06780d51231578eaec81f503ee27acb0395eb1ea2399c17882f5006e3a346f68233022200ac08e89199232578c79e55eb93d607dc08d81f503ee580c119802b08e657aab04c47314121c3477c560793d607dc6df960585ea046c6ca55d9ac0a57646de55fbabfe57cc1fd840d05c2176c0fa84030b9207dc2788473005608cc18896012c0627acb0295fb1b79581616082c51ccd580eb0182f505de3a42b01c5db0ba217242eb8dd505e24acab00c1f7023557feaf983fb081a0b842ed81f5080617240fb8eb51b4a3ae472a95ff058e13c4239802b04660c4473b89eb05fa046c6ec55ff9caa0b1c0fa81f72bde13747528473005608cc25b84b5053226eaafecda51d6a0fec20682e10bb607d42e481f704624adcafa802b09e23a9423a84dd0cae00e475489f9019a24bc97b80ad10ce35a43f095e0abf736846ca8d9f05de0b0c4f555f583ea07dcafa55f980d61a24af48d51006a57de0fb811b24d20b9c08e9482abeb095c1188635005527d68f6820b13e957ce0fa81f72be200acaf2c63d2bc957c631f86450dfd57be0fa81f713ee27e401555ed840e2542af5c9fd13f225ec0828ddf09ba3652af4c13724d14e76131939d1bd9579e09b8110abcb190c37f55e388e63bd432f82c1007211d478889bd051657746c04919923211d478888a1137a204405683b71b02578602f8088abbf065445055dd80be0512aedc63508ea11ccaed82c513f2137472d8257050a3bc43888a08abb707d46d68db11b3e195c12b828105060a146d48d511b7200d402f87110cfa1a9c45e88c125060edca08808b0a4a06bc0e481791b2d27ae0fa81f713d627a401555d98586367aaebc1f703ea4adc6d686790466574c01584750c6a36c412b93db05061a9c6ca8d51118200d402f83b70112575608e9268aba707dc0fa92b71b5a00b4022804f1aa2365c9bc86a70a6a23046e183b70ce257440e48da90502573aae8c1f7011a07f408e81131b29227e2fd8433113d573e1b78254ab9b09a41ec829c83df05cc1ef81eeab9719ac334854aab931e2435c85dcab8f08d4119830eab8b18142f2884aab87145c2d1854cab830ddcada55bf85620c52adec5e12ab91d0e39f87430c950b4615180fb05a156ee31d862f0e990b4618e84490df64832166c2d107d60b32adcc20d158156de11189268d6b1ad426b51f3889647caadac67104b556ce1358294862f0f64137829486270c5c2008312ab6302a414f52dd8bc253ac96e553d8c1a54f2ad7c269076956b63b8915cab5703d4102541d84d2507418855a98cce096aad3c7552ab5201619b80f91009569619b8804ab0b17dcac255a38dce0974ad0c44f0621567e39d836082a7147c0a95233889e48caacec42f0f5e0fca931c44f24c5566e2179284ab3310bcacbc7af08c955de309844b0eb655daacac42b07ba118aac9c31f05461b2406b82ceaaa7554c479520988964822ac8c7b108cd563e41e835eab1b0f5c99c520b888e482aac5c66d04ad20b60828303105a1402ab2c44f24611ffe212908b0e761ffc47c9564ab131ebc3cf92852b0f)) (q (ReplayFast.packedGroup 6 0x1e333800700be017402d8f111d1a391c3478285101212b412a8ed71e520d240e48166832b04b40ca80891e52017c2568f10847b04b41538811076e08f479e84a92bc23c4211ec2a710220edc0969409011252c46f6805d1ea258041868e8c82af36f402995d902ad06ce02d81b3010906560e5837282af011c6c0812d00a6399c0288e1b005a123424581570fb21f5c95792f525e608f4a67865d06923cf47aa84a509723c4479493bb0e9a1c8c7ac4157811a02240e5805f1e52128c788400581aa0fec20682e10bb617240028157106a011c02184f10142196440a84c309563bc40ca8ee88cb30b1426e8aef03f2048caf48dcc832b19640ca483581aa00140ab85db0b92230c23d84dd09e220d2461c8151ae2196425a84a11afa35d40cac7110cfa065411f483581aa00141fd840d05c2055c16288351aaa048c09d8aee906b2f8c0fb81130a1a25ea0fec1f91ab1055e0168d51008e01140218dad2bb2367c6cb8157098636e20abc8a1102221949bf84c11b69001606a802d02ae00146d881fd1b72193c46195d91b3e20d440883b70942129cae88dad1b6a166c93a48c3805a07d40fb92b7009e36b46cb84a71b6a4dfc0e588670fc257420fec157194e00160ab800501aa07f46ca802d024e20c46dc805f01121f6494192af1186367c32c8834918707d40fb92b7009e36b46cb8657292a12fc6da4835abb24bcc6cf433380be07dc08d830d106a36820fed5d500be00b4b0082e7061a368434482632bf2206c6d683b700a202140e18d9682af001406a802d07f61034170812d066607f402f8157106237a4b00830d1d1220d634495f69063017c388864f0cfa530a0abc05f08da04b401680b5106220d4778805300a2399470b822d047e202c40887bd076e055c0424835825a1b32418c7110c9e19f4461940883fb00b441a812d058a3c3438888c70fb2205c418832f05ce23440288e0f2c02378c97181fd1d0206cc0e48697253638f45bdc39f1d9923462ed85c909e23ba426e8cce918f193c2ed81f50ba217242eb81f725064abc11f8e5f256e233c7744835858a176c2e481f70d2a128425384f1106a234408d9269061a143446384dd14272f8c4bdc20d1999231e77888611cf920d609682c50d9a231c77882e70e220cbca0483b7106923461628ddf1bd213743888cce918f04b402c86cd1de2231c17792df263e5022463c0591de239f4776864f04f6051472d82810efa3b22430c05d0cfe57da38ec811076e0dca199c3330cb251cc40883b7000a035401681f709520514a04805f00ba378c7ad8e80866704b416280d5005a0fec20682e10bb607d42e485d703ee0ccc38e8861256e013c333824b051e13c446388d109ba3b2473e8e0b0392017404287d70e0a4cec78087230e9a12fc2a648d1996223246ff8e0b1c0e017432b83cb28b60212464c5c90bae05940ae8cc916f616c42a648c78b92176c27883fb0bae1e8c2a988c719623344664873b02ca388a463c4dd1d923bf4705835919721b1465d4861805a394c02e812d10c212d472d865725ee4c64044471d825a0b1400283fb081a0b8456893d307f617243d18c6918ce1b142848c5e8667001406a83fb081a0b84199871d28ea1a2c13d82e7077604b416283fb0812574c3ed93d310660dec19683c918b91c7600282850e3a1f960fb8f5a8e3b04b416280d5005a374c05a871d0fb21f9406c886189ba12d472d471d80b200b4044433386660a141448e5886670014345949f06651b3626e8860866739643f18e6f097e4f44730876d1cd90016206840306660c5417380d507f60b840fb8005001200b438e870d0d9a354402380451b5a57646cf8657065e4bcc95788308d9b1c34162832f1062231c95786cd047e205640a8053008e358240acd71008a396a38ec5db0b9236fc6c282c5008e13c477c84dd18be027c5774005881a100c199831105ce035401680052bb21c7432c92f3101e20cc40a832f0e221c347a08dbf0952577478a4815881a100caea8314800b1034201833306220c5406a83fb05c2176c0fa85c903ee4adc2788005001304740894005809e07dc0fa92b705ce00b40028815001123161cf88d0902b1c340fb81f5256e02243ec87d70fb64a0c97a8833065e0b146d68d970cae52546da95d7097e36e2004cdbf1df20b1426e8c5f049609a41408cb1197e0f0476d400583ee07d495b8005001202343ec87db25061f9441988151b7e4f8c77c481580be1c3419782c51b5a365c6d88657292a129c6da400980b6017c0fb81f5256e06bc40a8009034a068c462839f1c1e072476648c580b60024a6488c50ae607240e98e1280131c343578d9b001238e2462c70d0d5e36a47648009858a1374004481580b6017c70f8f151c920724a648eda8e3b57646cf8e6b025a1c341978831106a231c1db86cd1cb601446fe83730dfb07d40d781c903663964716839f03450cce06a86fd2bb225ec3868a130e3a23146b0812d0666205472943338dfa284c462871d1ac204b41fd840d05c203544bd870d2bb200b44648cab25364fbc1448e592ba61f6c4198332aba704b401685db0ba217242eb808906e6017c0e98e5f095a39829f7c02d1ac204b414f8e65073e38b402d80890cf2193c38688c2995719dc34e86911cba399402f864f298527be9f78088919307dc62d82f50236) (q (ReplayFast.packedGroup 6 0x11d411e4cb5876e23049fd80350ca61f6494194110a4a32e43eb92f518ba32d40044cb99ec63d9c9d58f5e996b1a543598475076e23049fd87d70e0a1f649418653047a017499b826298bb017c24b48c983ee232474c8f631b8e3d6ca048df49193127c94f8dbf18ba392232cc0350ca611eca0c94110b16149446486591b51232665d812d06e602240d788c900ba3a549e28dfe919332ec096808900be0dcc0df81af03ea07dc1198cb5050232e47078055119132ee6cb8dc306e205ec0d781d70116016c6cd4cb5825a0dcc04481af037e017c65a8cb9aaf605ec1b88e4c996b383ca008df8996307d40278178994f0ddc0bf48c988ea00aa11ec035274e4bdca0884d90a4a05d60ba929f1ebd05d633480871ec64fcc7b840878cd21c8c9d58f671d3a00de359932480133c7479093ab1e31001e11e8eb10012001c3be8ea0800f3694464803703c2001a01bc23d1d6200240ba8da51192329c76080871c66163c0fa81f71ad2016c176803700550bb62398475098d00de11e8eb1046639dc33f82311caa369401b8d69053204acafb813b1225021e0d781f503b60e8c6b481ad005e04ac2ab85811d5219f402f82ed010d329e3b88eb09193002411e8eb103ea329c0d183a31191329e00481f503ee38cc0ba8cb108e6329c01582331ced32c62c781f50b92175c0fb8ea51956380c2a68531036a258c4b0802a995707d42e485d702f250ac0bb4ca79c6608f4758825d001205d46d2840d03ea0fec0fb8473256e00ac16d87711d82329c0da8e03275e1ddc75e4ca792a2253c0668299015a24220bac009047a3ac406a858f081a0fec2e485d70ee23b043bb8ebd1d8a19a4391879527561d240ba836f0a9a0b6c24786e098bb06fc1b948c98ee23b023f7c3a10ec11f262538eac8ae718e436f454383ea15cc0d240099d5a130411e8eb100121d9c3e4802d1d5a369406a8d690fde531c46485431d411d9e32986551d4a014c72a45438fb24abc941802d18ba3b042a187671d4a329c0278e03283e3af4391836f0e99329e0168e5500aa52d41204767805a014c0288e551c0609041a4835b0ece3af22a1d2af250600b429294111d4a014c72a8543048131763ec9283005a1dac75e8ec512f614942a094111d4925ee3ca840d07f64e14372825105b523263ec92af250600b44648ea50ca65044292897b0ee63b024bdc7791d7a4eac76248c980a6014472a803b1c051fbe0fa805f00ba016c7548e771c6615cc0d683ad073e3b043b98ea08f9300240168015002e3ab46d280d5081a0fec0fb864d0cd619b43348ea505b6395475e88c91ad201544bd8525252e504443387e10f925244750812b0112017402d87ee92f735a472a897b10220904a48834929523a824bdc3b710ca4bdc067808900be129c75448c99d7a395475283fb0b9210242eb80431c06154c1c0853506b631dc65a809f019a2c3a004cead03ea07dc62e802b0c6a07dc0fa8ead18ba00ac23a8ea9047a3ac42598ea5098235a402f86531b4a00e446485252822219c3f081f7281202240048dd891933ab411e8eb101aa12cc75281f703ea317401588c91b4a25ec75e84751d523ab42608d6900be00e40fa812b01121f64941941f0ef2380c9958ea098bb08f46d2840d07f608c416d82310466130414c88c3137525ee3a387951d8923260fa81f70c8e40022a1c5430a82380c1ad8ebc847b36940fb81f5047a232401584731d4a00e423a8ea90c86191c43080d50cc210341fd84bf1d5a25ec16d8e550dbe197c26c92f710ba219c38292f50fc2130c6b493bb16e23b0475086ad051223a473b4b7180be24624bdc4751d5211cc7528ead0072191c2618d6900be1ab414782851d4239dc48c93c70fae3b0438292f511d124660e9808a9193232425f8eac919336941188e55006e0fec20682db0c8a035433086df09b208c472a84b509523a94754865f1192217497b48d19352082c52a48c9846639dc035868903ea1c1497a9405092e38cc2ab81ad118f0e149d148c381ae03344e78509122521860fa81f7278120d631c86e2902b017c3ec87d725064bd49d393971d7a1c8c76047ef9c6655ec73b423d896a3a9425f8ead098635a401680d50cc2369420683fb047a013c16d8e550cbe1fbc3ec9283255e4e9c97b941104823af426c852506922dc23f7cead0cb3073c1b9423d800e36920cac1f5080610240d281ad03be0ec206ac0d5000a3ad46d281951d4a12cc11e44a3901a021211ec0471ad201447018ead0396014c72a871d047d06560028da51d6a03540ca82c71caa013c00341958b92176c23d84f1000a369475a84dd01aa0fec20682e1032a013c11e8cb10496317a11ece0308f623220cac0051b4a3ad406a802d1caa137432b823f02af2464408400783f2380a002c0d5000a36f40038d81008607e470d4007800a0fec20682e101aa055c77a8dbd005a04b411e8e67009e386c0038f3d032a128c78887ef0cb23d423f7d601061a218474646598e1e19e49bc8531094e3ca2251c1f700be19f404483b7023657dc4608e8d27f60c347a84195800a0fec20682e101aa055c77a802d1b7a17242ed84f1047a399c02780071e7a386c0418ded00b2517479494d11eb9001e77a823d1cce199c70d81950fb21f5c3f78705000e12a478881671d1a1236142947882cf07dc34488b12739) (ReplayFast.packedGroup 6 0x36443ca8d6d046235c42e485d71b121214407804f049635642a9853506b23372407c66103ea07dc01589eb0c86288419486df0a122472242c3fb08121214afa804f06f9055e6c28d6102ae203c6b088130582318c7378d9098c717442eb82890fc6202425f8d8d1aba161c6bc855f18c539be6b687951b1212fc3bd8d78901f35841608d85081a100c6b2831105e20a9c5ed880f019e20cc105832c9027358433b86910d1e35946ba82f100d60a9c383826282af0a9c32f803902ad0cce1998812919300cc0178d9e9027035400480071b7235f4017812d1afa4a7c33b86950d2e4c8c74480890fae57dc26d467b809e570226dc705116237a21d2c05f26224eea199c8fd01a9065614286ac810b1f640424009800e07d40fb8009032a0e9495b8333005e04b433d8e6f119219f402f931301121f643eb87db076e4a0c97a88331182317465884db1e4204ec4094f21a7f64f6c6ef48139df2194c97b84d910263d9a26dc60903ee03d4934811b05ce14242868e9d0e1e3be4329941125ee144c26d94d49d3b0cbc06b8e4c9cdf19ec0ca800700120e9419981f703ea4adc11884750056013c2538e131cde32c274cc11b027532c679693fb1dd92dee02c84a71bcd2326096802f03ee07d495b8f151dd24fec32988bd11824a0c1db941106e6022429281af00ba016c6588e811c7a383c0d181c916f519ee00483a50cf606540038333025a00bc06a88c9094e4a7c33b86971d020174afb80891bc61f5c38288b291930e940fb81f5256e1a8446449ef9dda129c774467b832a001c00483a5066604b401781f703ea4adc33e805f01121f5c97a8c5d0aae19ec77681f522b63c043b988a51d924cb471c467b832a001c00483a5066604b4017867d2626017c04487d725ea317430485570fb620cc3f487050fb24a0c06a86b30dce19b4329941125ee179c28984d909b61b7c36d82b7290e02d4459867b0d2e1c0c173832d0416041a33dce9d22b61e5474c876b1d290cce0fb81f5256e001c06a86c11b6a36b401a867b1b7e129c79083331b6219f402f931118b919ee00380d50e1e3c8433d4333806a129c79083331b610e96003819500120354360840d07f60b6c7ad870f074a36d46cf8dbf0066129c6d8867d00be3c8404487d725ea31741998659810e36b2199c05f0cfa4c4c04486090fb20ccc9418d9509ea52f21d2c0071eb61c3c1fd840d05b6065400480d5005e04b44f783a50cfa017c97e80891cc239ac73987d90fae4a0c97a8c5d0aae12cc72d8653282214949c2915b1cda1dac32c49ef93de001a7adc007032a00247ad802f025a3d741d289ef894e27bc7304f5d8cfa017c76280891cc20edc46092cd0966396a7adc0071b6a129c76f8f21823a49a465a4b8381ae2e0a1d2c6a10bb617442e485d71cbe4bf4a58805d00b2016c78a8e811bc638f41d2944d073e0a7a772cee91d8a396a4f7d2fd2962017402c8f2d1d0a1f946f3467b93de11d40fa81f7046219b495b802b1b5a00b40278d970cf657440d981af0a86366a33dc7d9076e4a0c460941f27f64b346e18dbf0cf619fc3598dc71b421c8c99249ef83ea07dc6d88edf0cfa017c95b8dad006a27bc9664edf9b3e36c4762c05f296539be46083b703860dca65ac127025a36520cac1950012129c6bc41959b22001c65a8d710ca606546c28d751c463594119870f0012001c6a88ccf1aaa35e493486270a1239346a8840d03ea0fec0fb80d703f235647378cd915260b6c027802a9cdf0fec2018225043e08346178b6903ca117a726cc39041a34f2711c06b0929333e05a8123197f13ec940419581aa364465a8d71001235e46a880070d6607dc2538d750cfa32e46c68cbf199e046c9b08d550d2e019445284971aba155c0ca4ccf999e01ac0328d65061a3552667c1f5114a125c6ae8557034a07640fe4cbf8072194c4359283255e4bdca67876b09b235846c4866d27e132e6349929e996b354400380d5081a07d41fd81f7256e0b6c6b094b11b0a021e359866b09d21b7a004c00701aa10340fa83fb03ee00240438d511ae219ac95b82db1ac252c46c286b30eee36246c887950db9232606a84c70e3b1a5494f423d8b1e06bc0e981cb1d92382c0278caa810f001c2c780d5081a07d41fd81f70efa1ddc3b8823d256e0b6c32c80871b863b7c73692fd2962017402c8f5f1d2a37cc1d0944c8cb3371c73792fd2962017402c8f631d321f946fa408783ee07d495b84730cb24eac6e58e7325fa52c402e80868cb307dc0fa92b70a9219647728dcb1ce6232438e94ce8cb31e5432c48c983ea06bc0df81cb1bf20e8c0d146598cd611cc0fa81f70dba1b8432291f8847b17242eb8ec91dfa3c1411e8f008013163c06a847b0efa1ddc3b880090b92175c6b68d891b22363411ec66927561c8c3ca95810a99002606a80070ee21ddc3be858f006a08f432c885d25061c1497a88bd27f600249668cb9119232d402f8c5d0b2e022a65accb51e3132ee65d86970d263a6265dcf630d363a42464c8c90d2a1a647b14cb980ba098c19180888013001c06a877d047a196494188bd27f61dc43bb847b0b1e17242eb86770cfa19fc004854b119232d62e885d71e3a3a0439188e6801303544648008847b00d43b887770ca61f641db9283118250449fd8593196a19dc33e867f006a194ca0885250012))))) (q (q (q (ReplayFast.packedGroup 6 0x4ec1018aba9d3b03d4004800702763a7403d810b8216359274ec58f092617442eb8d5d0b0a080c2ae8ac89ce70b04ac58d60821703d4003825d080610341878d690d12354405a800900ae042c27d81191b091b369b086cd1b0132ae0df855d0799002600380091b4a04ac0908d6900da3762004c131025e04a46a8806d1b29001e1fd8403001212dc00380af1ce632ac1468e9c995739cc00484b7000e02bc1fd840319563a7622f9344995739cc00484b7000e02bc9a28009096e001c73980af1956141c9a64cab81aa0fec2018009096e001c8f685d70b92130405780a71956153420682db1ce61b84ac4934c9ce7002425b8007015e02b405381f503ee39cc015890d040e2422739c009096e001c05780ad1217242c1038910930308344c04e599222082c4954b6d840e2a824e6caed1187082c55c40078012001c20683fb139a08c416d89bb11860b04af482331b42100cae38d9505de26fa461c2311186367a4e6c009139a01140218e59001227341fd840d008a0b6c5b68043000e39cc1608d969ce700244e6804303f202946d685c90bae13042a68db5038e14c45ba4b6d9786081c1048b6d013a2b4272cce591b3d27360fa81f7139a00aa67cc207043a087c61649cd8c6a39cc12c89cd122a25dc2868cf8939b00240038403023a02c44f1832b139939ce4bb80d5081a0fec16d8e6f04122452737c6430c6a142436f4e5983f237f2709c04302fd381e0b2824099f308344ef4cdd841a295a65ac5db0ba217242eb8db10582397a638ce5305de374a635ce5325c6399256dcadb01ae2b42631c40d0806318a4fac96d040e26b24e6d231139925eeaf6897890c30f7c14a457d9b221e546c443338bb610342e884030b92175c0fb831113e9048e0e6808c81b3384c0e98e0680ab01742be938680130024003833300aa36e47a08d7d005e04b406c812310c23a2402e806180c24e1a430c475025a07d40fb8233005601440278ef11cca0a9c40883b7094e02340e78f24824703640048055024635f2128c13b15a5048e70b85c90bae129c250854d000e36e42508ef1094e3c9429881231cca072c096802f011a1f64941941f1e8a07dc0fa8475046200ac06a897b1e99048e017945081b3002402a80071b720ccc20684031e1a036417383151e823c343408d7d00be04b40178485262649a428680890fb620cc3778e9c81b3002402a83331e82001c6dc81f7199e046c6f440558666001c06a840d07f6100c330805505b603646a88d85024612a46ba86ad050a0c4466796011aa9048e6c281f703ea4adc20684030d221a3c34688611aca0c4402782f1097e35646c68d751ae217442e485d71af2160c2a685310ab633e206cc4bf000e036465a840d0666100c18a81f703ea0fec02a82db256e204c2ed85d10b92175c12886770d221a3cb018ced19ba048c63a8c6f13831bbc9594251800e036465a840d0666100c18a81f703ea0fec02a82db256e204c11885c90bae12a466e827b2c0627040158251009e1534676805d18d6022463887d702ca1c1470f94971b9933b66d08e911d02333c6ea49c1ac06270266ec33301b2001c65a840d08060c540fb81f507f6015416d8231048e0a14015960302762472631c3112c01204e01780351b5903661fd840d00aa0b6c06a86610666036218dc691102503660fb840d0806046c246831080ab0ccc25a80d906360152582ccc7041a2f82434c3fb0806117a18dc007081a100c2838509090a0c5465a8869160a0c6c576831f165d0c6e18d832115ed2c165738c63160d21a60038cb5081a100c18a83fb047a580c348827b0512117a407d2950db908f6582820d1575015606a84b501b219841998007081a07d420185c90bae07dc36f86430c8a18e4015880f047a12fc356854b05120a3c18880552c0232d4b01886907b60f840bd4869ac02001c434813b15ce318e1938afc90d333b41058bfe847b035440781f703ea198436f86430c8a00ac01684b501b20ccc003840d080621a4246804f062212fc2549601196a396466e87d90fae4a0c97a8e6f18c608f47764e6f9e323d7c9ed8df299bb022466e805f1d99396604687d9250639646d68c631b85396672c8c631df23ba4a3e8dde9cb33c647af947d1be5318ea0f93a71c2521a606a85c907f6203c0fb81f50cc21b7c3218645005600b425a80d9000e10242eb805506f612fc2a5817b035e12fc4348d9f1cb63984736837326324e9a434c131097e12a44348cdd0fb24abca488efd054e370a407c1f703ea035433086df0c861914015802d0c721b8425a80d90666001c20684030f2a12fc254880f2c020c44246881310d2318c0894dcb9b3e39ac72e812d0d024c4a631c11d19ba318c7394cdd8112023402f81d31e11318e6e587d9255e0a9c78248699b523b347648e5900be197c0a2481385121ab2407c13b097e174406a86e10f2a1724314850e8247016443440d9866636146a88007081a100c06c8d6506221a0cb008d55016a048c031810b02af13ec2548d7481b3001c19980d50cc235440ab86e10dba18e46b8840d08060364242831481b3136401c827b2c020a146aa8d61016a048c160865f28e64b9c06c44858a1249a20abcd711b0a198420684030b92175c0ab848d1aca0c441788485051e573c09e8d891ab2154c29a8c70890b19842468d6505e2) (ReplayFast.packedGroup 6 0x12143ec9283282214943eb92f5255e035478880831e52131c9d393bb1eaa3d6433187230a5b52743a6448582ce047406a8f1100be4adc77a80051cce00fc044416781aa3c4402f92b71dea0014733803f02ce022c10d808882cf001473381671e524adc77a865f007e0fec2e487d925064abca0892f70482149426c83490e723d5428786e50c4e4a120b3c0d51e22017c95b8ef5000a399c01f85d10bae163c0b38e470b0a06fc045808301aa4adc2c784c71e223bd43ec87d725064bd49d393bb1eaa4e6c7ac41678106035495b858f098e3c4402f8ef5000a399c32f803f02ce14b40448f5b1d1a1f6415b807b25063d7c0034167a62237b403a9268823f4c64a0340d5a56e3bd40028e67007e129c79480d5291e047c70d80051cce4adc77a865f007e07d43ec9283255e50441208525069205fc9bd8f4c81ab047c70d847500ae01747468f5d0092035208fc0051cce12a479e84a71e524adc77a865f007e072ca2c945d10ce015c02c87e11bda57540464005800a003c02580d4800b4adc77a80051e7a130c25f84a91b023ca4788803500be047c242813d04563b5c14281d302ce022a242c0051e7a130c6c084a91e22017c95b8ef5006a12fc7948e1b090a0a14a0381679d6a3a343eb92810e0a059a242c0051e7a12fc794811f0cce09641b78ed70eea20bc7ac411f800a3cf42618d8109523c4402f92b71dea12fc7948f55274e219c3f0811f280e386a08fc4bf1e523d5409e877b1dad00160028d8109823ca498a80051b02130479484692601001695b8ef50ca608c40fa81f7006a00147888475094e00ac794805700fa51747238e1b037e022c3ec928328224e9c2928ca71ea9001602f867d256e3bd401a8653090a031c6de811f28124c4c3ec87d7076e13e427a84fb25061c1497a88c11ea2504497b8c5d0d4e179c2ab8513109e234c9918e8d0e2e001403d8e4722b62294005532391621c5a6dec0c7256e017c33e8ef5006a11ac6f68dbd023a022498980071d6a1f643eb83b700ea01dc38292f51182391c7468c5d27f61d3c2b18609031e535a6dec05f256e3bd401a8dbd0fae531a6dec05f0e0a49a408b807705ce098c746448580be4adc77a803503ee36f49918ded026a03ac24284d900ee4bdc08b8e8d10ba4a561739294a6474adc77a92ef2623049c75a52ef80be00d404493130fb21f5c27c84f525064bd4a528c5ca56f10340fa83fb03ee12d425084b3096e3cf47888f291b0219f49778dbd09d647e402680f1023a04d46f68eb505ba073c95b808d0fae1c1497a92e3280a3a3403d8e46a5df12dc6c084b31e524c4470d81cb25de399c0fb81f5256e00bc2508f1100be12d479e867d01161f5c38292f5280a391c03a807b1bda3a349718eb4a6234bbc733805309663ca425a8f3d03ea1ddc7aa8549194d4bbe25b8d81005e4bbc70d8051096e360401784b51e7a12cc7949311262b1ddc7aa5311a5de386c25a8f3d09663ca40fa854902fe0dc4980c77d1dad4bbe25b8d81096a3cf432a84a11e22017c33e84b31e52501c3eb87770efa1dc497a8f551dae3d6462e94050aae5154a098e8ca5cf03d409d52c984062f1294ac70504c54a0602b86891956391c03a93151bd947e602684eb2681400620683fb03ee03ac077804b05b93d7e25a8ef5006a03bc26c94929ebb07d40fb823300fe00aa7adc65f007e4c6c9794f4d801e0352776d5d9058e395276fc20d18493a7632786a69ce73224661c20b17a932f61038aca99533c547248e9119563cb240cc5f129e51b3603f947e85cb082c56c423f9dbe36e20fecbc3020a3182085c0070216355403b8d6500ea35740fe82e5047e0a3c6b683891aa235a43668d81058a0fec20682e10812100c1d7800915d6043c6548cc30642117c65e423f800e35a40858d5500ee1b3402b80091b023544162881900f235d46b286891ac208fca3d880a85cb001c0078d690216355403b81fd07f6103436682e100ae36046a882c500f235d46b2868900ea35745e182e51ac208fc405870525ea4e8c0c98496903335946b48d850e1a0ee2366c1fd000e042c6aa80791aea01dc6b2868900ea35746b480570d9a361425f8d79270e4e34a0246cd91fa07f21dcc2f127ce4e1a0fec0070216355403b8d651ad200246a881fd05e236141738d7d00ea357403c840d07f6045c1dc82e11b020b14388850d17da083466c43b99aea1acc45387030d2636320fecd5500ee35946b48d7d00f235d434480751aba015c131881b0e0a21c445d8e73053a07f408783b9280a125c6bc8557096635c49fd915b1b090ee66ae8d651aea174420184090bae36341dc858d0ace0e4c67141fd9aaa39cc03b8d6500ae01e46ba868904c6206441986cd1b02205c95794cf1ac219b40078e9d056e096c1b681fc9d3b355403b8d6500ae01e46ba868904c6206441980751aba0cb422a8d91139a09141058225043a2b2c54e92c90c4e2b242ae8d789ce701dc6b2805700f235d43448263103220cc3668d81001e39cc1968e9d021e4c0274ec20b1789042e003810b1aea01f46ae8d6900fe3594177840301ea10341878eec8d9b0b14388832e8217042c6b48f4d05ea361434b82e71d3a35e46a8800909661b346b84f4d800e042c03d8d5d01ea35a47a6826b02764bba739c2b71ce53d36003810b00f63574776c0f50012)) (q (ReplayFast.packedGroup 6 0x206c15b83b7011200b4040417580c200140fb8e771d023a443878ec51ca602d616c804b010313b40784061800e002402b8f51010201dc03a817500c202d473b8da11d0238bc017867d01121f5c1db92f5118250147a684b31d0902d6003808100ee05d47a8806100ea015c004867f031a204c01780311b4a36c46cd80b51b7e365c71193210ca236a49d78dc2831b19fc003807500ae002404487d7076e1c1446092df031a0bc47548e33262632ac3798ead09664b34752418d800e015c33f800901121f5c382826525ea1f6403b807501ea3c547248ca908da4c4c24b86090ac6063c25994d71df10186003805700123ac46dc8e891e8200bc030417581020014359800700ea01dc7a88057001205d40c68db11d0238f401780890fae1c1496f838305ce55b478e418d8012001c02b8f51010201dc03a80050d6605d40c68cb90169063633e80f5005e022498987d90fae1c1497a818d1c5e4c7496f418d8cfa125c304846d000a1acc37388a5280a158c0c692df27460b9c0c7956d1e6a535c2598f00831b1b9c0028cbb253d05d67868db91d12390c0178689114e02247a487d7252a55b205acd9b1b42229c6e340819ea202d40408f0d1bc63aa46d8800528121f5c38292e31d02001c02b800f00123c446d88de31e2a5214676870f05ea001433694090fb60edc41988c1065e4fec15b8ee904ae12cc1408f090efa3b32040c0b51ea2001c02b8009031a19f4040807b045a00bc04493130fb21f5c1db928325ea230427a8dd91b9e50146f381751bde12cc790417580f6373c373817489eb001c03d800509f605d47888e4884a31a5c37f41758cfa015c24b855704ba00144529405197605d4128929f1e59094612e8cbb000a12cc94f8ef882eb097465d80050cda003c00f84090bae194c97b941109b214940ba8251050209641b784f50e5e00dc7b144f5a2b61f8a0baccbb000a1de40ba4251a53e3b6a116c67d1b2a366c74687d90fae4a0c97a91c1092e501427a84f91b6a12cc40994bd1b59020633e800700ae00142068403061e0204409802f1b4a36546d088b311b2206c6df88710d6612cc24b956d1b6a156c6e34081880610341878083000e020433e8057001200142ed85d10b92175c04487d70e0a4bd424b8557045a37646ea938727464acc1c281a704a2502c6fa425181121f5c38283a52676379c0ef8ddc845b19f40038057001202243eb92f5092e155c3828403081a0c3c0418081000a4f6c1168eb91cee1acc9d183852ada069c76083a526763ab40ef8ea0845b4b8c08c8cec83fb194c97b418d800e015c0048eb11b7237a401780890fae1c140c68e4300f63a2434488b0831b3ac46f48db9000e3d4404181830102333c7a08697020f4a7c00240b59ea2001c02b8009081a100c99488c901121f643eb92af25ea094423681fd05ce0c3c13a831500f609ac0838eb11cca36e46f48e43045a051416080b50f8218ac5e1818d092d041e2368009000e015c46480890fae1fa497a93290cfa125c32c8dd31b3e38b405a8107031a064c4e387bc8cb30024003805701121f5c97a867d092e11b43f487d9045a19646ec8da51c6602d43e0818d020d196632a867d000a4bf46ca92ef0cb109467868ea9196a228472e41fd800e07f4041829904e6002402b88c91ea202243eb92f504a21c0c6e58ec51ebe4bf43878dbe8e074d840024251800e020c14c827300f6002402b88c9000a02243eb92f50fb24abc00e8eb11cca36e46f48e43054e051466788a51de219747a08f49047f22a47a241fd80123d4446487031ebe176c2e880832652001c02b85c90bae02243eb92f518c209440fe8dcb1cbd07f6004800700ae232404487d9255e3d7c0fe86f3063e22847a041fda652001c02b8009047e4bf416081fd1bd1372e6e993db1cd531864648c6118de372c160831f047d3d7e7548dd91d623ae433c8f5989f64c4a381c8c92652001c02b8009000a1acc0438f591d623a9404486530fb24a0c97b870309b218bc0474f598106002412893290012020c09d8ad1063e2b8a7aac683270e098c17e8dd89ea3100c0038079081a01fc187807d00ae00240028f3d09423d4475c8e771bb252146d24f519ea237bc6f48dd5277a377a7a8ce8d0fae0edc38288c11e9a22cca4b8f409e9b3a2474893fb1cf93a3604694091d193cf63598f298d2a1c0a788c697253d3bd66768e769daf1ec428386da9b03012c6c047e3881a100ca0a95210fc535460908d509d6b19ac73080511d6a13a42484eb58a9239b63bb8e6c9d1b06dc6cd4e678d2e4d82723c1250256365270dc1a103d937b60ea80b09b7b22240044d818cda0b6412b4cdd841633724c8c991044a26b2653c20904422642444c4ed26811216099800682cf081c562415b801e010400340d5a68a4bc2065c3fb0b921b8436f86690f3d00160658d8109563c442618f3d0cfa130479481f5000a217497a94050ee2391c7ac877d00de3b5c1d181db034500160658d8109863cf42608f29256e3bd40028e670cbe00fc0fa941128b2149470d804302f2078498040cba56e3bd40028e670cbe00fc116846b01aa3c4402f8167023a12143ec87d725064abc97a941125ee179c653858f097e3cf433e9313092e3d6c12086090996144c39c884f294a2224065853b02b61f02653d2b71dea0014733865f007e) (q (ReplayFast.packedGroup 6 0x3d244528e4303be2312047c03b1de2197c01a800503ee13d40448f5b0fb20adc94194c101e100ee00281f503ee11cc02684ef01e24d0415b82d9023a3994019803b1d1208cc7ae802b1e1a015c03b807b011237a472187d90fae4abc97a92f327b6229432e8f411e9232ec11f403b8066047402e80890fb21f5c957870525e618ac45881351bd1000e0308083000a000c23a803b005a00d401980311eba1284065403b8006018400280d9036600ec2b181b3000a13b423a84931eba1f9402680490096377c7528e0b1cb6016409389ef0112072c3ec830b255e023c77e403b80c2000c06c81b308ea0bec7ae804d0092012c7528ef90e1e00ec08e812724d2377a17dc061000603640d984a11cfa063402e8ea51bbe049c0448ea52c060cca0d9c00509da031c0fb800f00ae01fc03c80f126820b6408e84a11cb6022473e82fb1bbd03660018061000a103420181f708f603640d9800f00ae01e418784ed1e7a2224078811d056e0b640448f5b1caa31c419941b381b2000c03080050366158e20684031e7a063418741b381b2194c23d800308ea01840d98e7700ba150c0248e0328ba1f222a1c00509da07d40fb8889005603c408e8231056e13e67ad8e5483670634b0181b300b20ccc093808886671f5c1db870511824b7c7a641b39baa0ccc02e849481b3000c23a806100fe3d7402480d9023a13e409381b324d2373227cc11d00fe49a40928dd88367150c08e84751eba012c03f8653024e0ccc27c86790e1e22f44609379255e0edc29881b3011649a45bd454388ea3d74025804900fe1f941dc811d000a13b425380ef056e150c02c812728ba3ab22a1cdd32912379a1dcce03024e373206cc061000611d47ae804b00921a74329800501b20ee470193fb253e387a1dcc00308ea3d7403080490096194c06c800507721f6494192af09da5044a0f94190a8600142538e611e62023e4508669056e023a2a1c4751eba012c32985431c0e39522a1c47b094e32c227cc18d06664fec6ec43b983860232199c5db0ba217242eb818d2565036600788bd11824a0c95783b728220224046805b035e06cc6fc88c50a8603620d9c3330df900ee72d8e0b0caa3be433c86a7117a230495783b7007602340d98ec9035e231471c433382c20902065ce5b1c1619b46c082d904b60db414e400380c2001400186b301960ccc0168035006600c400281f709da03c416c8e5b1bfa19ac24884b30a9239b47304333800a0ee419984f5823a2222199c3b9018e00140fb84f900be02243ec9283255e13b40788563056e228419984f48ac7017c04487d70e0a1f649579283000a1acc06385c90bae07dc07882b705b222841998c6b1cb608cc34b84730cd6124425986db1d6a1d042a744f9800a07dc2768889026a03c46f182b705b2016472e8089101a22821dcc0050d6613e427683b889f3012c026800f018e176c2e885c90bae0adc07084f925064abc4508e5f1cb604c419944f989f21f649fa44f983ee017c02e80591d02378c18681108773012c024804d018e03bc08e83b90fb20224046805f00ba016c0d78ee91c1e39747408e3d0ca607044628ecc8773001495783b91c16396c32a82410dbe0d6c3348efc87734a0c00283331c1e507c78c86690dbd0cce02f867d01124c4c3eb92f502eb196424b40cb800a07dc754805f02ea08b404487d925064abc19984ed01e2013402487671d4a380ca08941f0a4a3af49c280ca8667001415b82d911423952116c1f7077105d602f800503ee04740ba802d006a03ac2778ea482eb04740028889023a19f4063804d00961d9c7528e5502ea03bc15b88a11016204497a88652382125c97b84cb0c1252f20bac4ed0009000e0308005000604740ba8ea91d72017c444802d0cfa031c002804d00963a9472a84ed01de0adc450880b10224bd4432822c82eb047400285db0ba217242eb812702ea0ccc959888909ef003c93443338cfa0014387833309da4d04077802d009a012c15b8e5b0caa577a199c67d00be031c01a93fb117a22ec94192f5045b470424b84f709e652f20bac0051e2a13b444491f901de00b40258ee9056e39749fd92b11141000e03081f502ea08cc116800309f23c5433c870f06664fec32988bd11824a0c1db941101120234292805700b606bc71e81a3073e3b340e493991c1d0cce00281f503ee3ba4239804d00560ccc02b94aa89f3031c00281f700be19f498980890fb21f5c1db9283255e4bd446084970ac61c0c32c8ef909f213bc45087bd856e03c232cc6090ca6196497b47038c12031c026804b1df239ac32994930cb3132ca524563800a1c3c27d93fb1d8a13d4026804b1dc913d627681f709ea04d40754003846600140fa81f7005a000c01a803309f21c3c1998cbf09ea01dc01584731dca020616c80808667176c2e885c90bae07dc72f83331dd113e60fb8ef9066639aa27ac1f71bbe0ccc6e9422d82ea018400281f7045a3d7c1dcc02d077108b603b818d826a49a20bac061081a100c188817500ba06347548eb911b208b46ec43b9806a00cc7528e55066713bc16c80f0845b04d408b418f80ba003c01695f6831b05d402e8061018e06340c7800f005a012c0448e6b05f60cca0c7c18d00ba031c00281f709da2224078813505b237bc735803305f602220c6c05d000a07dc38793870772) (ReplayFast.packedGroup 6 0x35841198d551af235a40fa81f71b0a0bd40ab8a1728e200ac0248d588397070411981bf000601cc0ad8d55028a35e46b4810b1afa072c6c282f50e1e19e41168d7508ea3d7425080491ae24e7c6ac422d83ea07dc24984fb142e00ac0efc04d098d072e0e08e67000907060df800300e6056c6aa81451af235a40028d6505de018c0e081cb1ae907066b2810b1ad212842b18d711b0a4ef42548d7c837f01cc001810b000a003c0fb84ed01e20b6400f815b1aaa35a42068403037e07046ba8f5d00fa12a41878d5d05324b220e0c00300e6056c6aa81451af210342e884030bae124c0e0830f00f609ac6ae85850aba080c5e941c1800a000c0398d6902b635540df8057028a35e40e0807b1aca072e46c80ed1b0a206c35988712ada4e5c6c641c1892635e42e885d71aba16142ae820317f506fe17382f505de36147338d6482b7000c039810b000a056c00781351111056e001807302164b440018073026a042a083c3e105290206036848480e701cc0ad8005012a0202039c15b000a01cc040c107000d01ce0ad8145000a17442eb807300e2026c04c806d00de16140408403081a0c3c5698a9f156e2b7c0c38e331c5e0bbc6e74195994e39620c7c0e50db5051625384c10289032e03580ca82eb01ac46c4145897e000c6ba8d7d0cfa000c08580c7000a07dc25984ed1ae2051409a8d5500ca063407882b705b2358401f80b51016204497a886502ea47020c6c0030216194c00284ed005a012402580e11ab23584370857d283e0d6c9df4145800a13b444480ef005a012402582b71ab2358405a9275102214d44328d890cd236443ca803f0cbe524ca0884d90a4a4e0a083c139111102d601f865f25e5020608e8dbc8007000c2548005000602d404084b5020e063c7748145000e002402b80890fae1c140c680771d024e1c47e8f14831b174408385c90bb6175c0028003016a12d477481451b62063c0408009000e015c04487d9255e0a9c72f87d70e0a19840ca8f151eaa12347404145800a07dc2768889026a03c408e8de305b2016472e803301121f6494181f71eb60634a494107800a000c05a8107010300cc01a81f7096a204c0408e5a820f017c05a8003000a07dc0a28107096a13b4444813501e2047415b82d901121f5c97a8dcb1eb6377c9ed8ef883670a146c0410780061a2c0834145800a000c47e8144832b1a2c359840d08064bb4a18868b0d664bac003414580be002404487d725ea1c14003818f000a000c33081bf03661a4403d81c10c561a046df8145032a372a0e0c05f01121f5c97a9313092e0704724855d097e3cb20e0c4fb1b9e12fc2ae8de6837f017c00480890fae4bd4382800700ee01d40df849703824e1c71784bf0aba3a120e0c00700ee01d424984bf195106fe34086891d2106ce2498ef52c0603b20c7c005016a063c754805f000619840fb84b51d4a12fc0d984ed111203c408e82b705b213e20d9cead006a3aa402f85d10bae001c0048089074a1f5c40a8ec10e0a4bd434688e90d5a39dc137807b0b0a1d920c7c003031e12b4756418f831e01e46ec840308ea02d47ae840d061e39dc02e80030d1e00140df8da5290a06ca0dfc18f00fa38cc0df840308ea02d47ae840d00f20c3c73b805d00061a3c002822d01161f5c3828f5503674d8475c418f88ea02d47ae8e7700ba000c00384a50a863a920c6c4d90f7902d60c6818f016a3aa20c7c00f000e01240c68e03009639540268ea5005a0014001805f03be3a840c788fd1cee3ae463188d91bb1063e3488289285d0636007800700960124026802d0006103420180b5031e1a440e5818d062a09ec14481c100be06cc11f81c905f6022c0ef87d725ea372a17dcef91bbe049ca3b423f801e001c024802d1c3e0ee46e686811eb106ce76d8ddd0d0206ca0efc08f03921f7c40841c19dd2383c72e8de31d9a197c09381c0831b003c0c680068397000c0c78691020d063e0c780b5000a000c47e800f1d0200b47488c630d0237540d9c1271eb1063e05a800f0006001412e805d031e23f4631960303661f5c382938704c61a2478a41b3801e001c024802d0112022c09383b90396379a0c7c4bf0005032e34488f0816b12a4001408f8cbe515a030c16502be2a8a01dc8670fc20232001c06100063ac401d8ef1006a02d474480cb1e1a023c098868900ba02240c784db0fad023e00180b51d1201740308eb100763bc401a8083000a13d404780891cca1f643368d8105b2096c941829d06da0dbc70b941f1e89032e00180b51d1201740308eb100763bc401a800503ee032c007807909ea023c6f480891cca1f643eb82d925061c1407893a109b24e02065c475000601840fa81f70196399406cc231009600aa065c061016a000c7448eb100ba00ec778803501b202243ec92af2506197c0479411048201240b28e16816b000c0308eb100763bc405a84751eba01fc024804b1c2e399432f80d90382032c769805b1c8623140d781df011a3c943ec92832929036608e812724d237a2065c00300c23ac401d8ef1016a11d47ae804b1cca197c0248e17006a02243ec928328b2129c79240b5800a07dc78680cb016a3992065c05f00763bc404780491c2e04c432f805f006a001404481c10fb21f5c7699283255e4bd4a08941f28b209042928f451e4a0d24334874d0e46)))) (q (q (ReplayFast.packedGroup 6 0x8400d8114919b20744665021810607aa28cc5190ec93d8e39c8d488e4f1c9c3a44f5f809205da7aec0e705b53d6e396851f068d3d6621a86d91cee489a788cf591e2234227acc3c90782346a1afc33706bd3d56134845124ad3d46010801301d53d3601080ea82c31cec2f481612a1d3d163d895009e831134aa34e078c16381a17cc33705f13cf62d2854e9e6b108c40a4f31846208cc14b4e8182ca3a026b2cd651a023cb63778cf29acb1bc46b24f25808203aa790c34307653ad6063823911fe3ad416d4f1d885a119217cc75705f11fb6ac787ec87e30a5c1f8829c88c311341ea84609e33059439c83609e2b1a3c32543058e620c12788c3c31a093c368f887bc9e131c8cadd876084e309c414d4f0181ea0c3a77ec34307713be61ea8466901f446c407911687e30114ada42c987e20d2c1644ef5888a1d6c9a883a4901f19a44074ef185b63b363368ecc9143228447a4ee98686104a772c2ab24563b6e16e804b1da7199c12c4ecd808a0962182c23906bd0c0618283ef06013b26912923f2a313b1633186ad0c761d2275ac2a10f893ac633382de900748ec4014ead82ca567a6f3cde72449236634888d89d5317c40b295349d4b0cdc47f8901107621143e68361072e06d43c14ea1808605da74ec62f0e913a462f88e8da91654c2744c05328dd1fee3fd883d06b93a1633187489d0349b41b04e7d8026006c0584e7785c20b74736c04b0fcd39ae25585849ccf008c00a80ea9ccb012c02483789a4b1d5c6924e61887e493272fc4190595397600781789cb71114aaa4e53862a0c4403b92d09c9351e41884e4388661d142fd87a29c7b095c02283789c7318ec3564e3388564ce2717c6cb1a7938b61888313056247d2711c189030a313a2d1c5a30a2e12249484e1fa22e432c1638ff084af0de46ee82569c1f49346204e0b8cda1b72703c75b0f5937f63c493a89bf3145c2d18df58bf212242a54def9b860c4a6f4c69700f60c3a6f3c8ed0c1e450234bc315061e1a5c13e4de38bf24ad26efc72324aa1d1a6eec3790ce20df26ecc297053e01c494d4dd5808605e26cacd9506f5209e33692648723112441383909ba701d40d14dcf91fe365a17cc44123e2210417c88489b9b1a4494d43038de20c0a6e5c6990ec1371e3ac85130b26064c2b64dc38d361d826dfc7d1120936f62ea85c70a9936e63dc889e9b6b0c8c22486f129c136c69b4800f268536b6307942c9b53031ca5c4da1833a55426cfd35708c1366e8f88d97888248426cac3ff08c535a63468d690ec136463778d2e9a4b1d546924d8d888a558a6c4c33d075d23e647c87929afb01040584d798e8e0dea6b0c3871ac135d60aa83789ae31a343b04d6d889254626b4c6330d59359637d8d429ac311041c582f728d1357603781a899db01c4a224ce1862a0c3c34b8ccf80e209f2666c185072d32fe20e878e85f30be43d34cbb8866541a374c11d0a1d0aa615486e9060532e62e28584996b183ca574cb180da01d40f54cab833e12742c44ca9846e271a1c8c39105fd0be61f882f90729329e2d581f092a7163c0f8443daac2254c21e4c718e8e0df2450c0cf10f6557221ec5ed0d96228221dc43b087a2ff2635c3c3183d23c620383f9081a23c2631cbb703262d9a630c40707f20dea5bdc24d154702bc14f4a93973234940c38c1e8e5f0d043974a8f809e095a50bca8f1526192a4f7c6c71999271e19f802a915305cc45449198622236418a48f1a45a510420948e980f2131a46cc07704f923261228298918b18cc3178764914b10c445248b38e52192a13bc07104ed22a624485b10aa1229616e836586ca104a450c0d12ab92226362871b102b1b14ac1481385620c2a406c2ab05b91fce22495788213174c08447e98852537a3f2c4452a3d1f8e33f8e9c8fbf017448c47db883e557a3e4c05d27c11ef6224953a862f025c18b42d18c1e0b423d0c4312a051d9e01f92748e0700f4a2c46fd80c64e82268c46f09a11236309848c874b11141d240ed80d603b2335c6712b9d196601e941e8afb15d496345638cce4eca2a1c06911490da68b1876b0ee61dc48b0426f8cda09ba0efc36903bd070633781c089f3014ca3344f5885e561226dc05326e1133e302952c891b112c3d44485886605cc3a2837c877309a480243a58c1645d21cdcdb71b6a17721c8d1f10f4e0e44424439988020fd416e433386424be2185c451099d0bee20383f7048a0b72153c55b204109ee36c87a084df012c16c825a847f00d4329867d047e022c3ec87d725064bd4a08859318b908fe33e80350ca6166c2cb937d282108b61cd83ed0731077e0a487f28397017496f41c180a250f20dfc06f028e07540d440d983ea07dc06c41b38ae21d8a0c6c6692705056e3ca81578c4e1ec20a2c6ef19c1042e243826280e701d40d6402d841634b2001c15b028a000c0398d7902160014206840309da055c18781b31afa06fc6ba84751eba12840168049009635c40c68d591ac203bc29882b724e906fe00180730366056c20181572b8e06fc0a2810b0926077c0fa81f705da00aa0d9c00502b610342018157062a1acc187800300e6042c27681451af219840d984b527ba1b6c6b08d71056e00fc93a852f0af9055e0df815b028a000c039810b000a07040e5869103664d84348827b051235b408584b51ae2) (q (ReplayFast.packedGroup 6 0x38143c4840f080a38d492d83109c6b3a0c0328dd7015a045a5c2c0af17093816141828d0956231ca3e806b17271dcc78f48c79d9e01ac73d44bb8ee61dc476841dd8e0a39e475193c91c6a1dcc761877d1d5e12bc2ba8eab118e1d8a08ac28d05221e1442e81151d663a8c3bc8ebf0ce21dcc761877d1d5e12ec753883f0ca61494a088545007a381208ac8bb051a0a0c14884050816056c76a8e8b09563c3c03581150ea24f1c453838b26760ec47938e451036077443893310aae06fc70c8ed507fa101422f8457038a2e4a08ac29105060a3445d815b1d1612ac787868900d63d2ca3b8263103621c49988557022a523e349948e822b3a2c207840506223d0c0ba8deb00da04dc08a80b91b763b541fe840508be04bc22b8afca91f1e1c3af54898c5e1d7aa3bc2911e960a0c745878905ce0bc4ab68f42a8e71e243c3823108e619cc325415b8f12176420885cf0b8e08c40ad84751dae19cc8fc94769daf1e2476b8ecb27f64ccc76e4ed788ea1e242ec87870822173c2e382311dae47e4325869528e652163b98f02a8e74fec3b98f64a59b3d4c9fd8ef69daf19b43388ed70cfe3b663bc8e969daf23743bc8f5682b71e24a399485290e04641738ed702b6496ca3e415b8ef2237476c8f131e361df4785815b1e453b66076881b10e24cc42ab877911ba1df43b9915b00163cdc7b9815b1ed53b5ea4387890f0a3b2c9668711249e3b9c76b8ed8a90f19f433f8e82a90b1e243c3823108e619cc325869328ed51fe73d947d8ee63a6aa3bd47728f71df43b88ee2a8ef51dc25d8ed0a8ef12eca3ac7731e6d51cea398ecf1e2e4fec3be8eeb09763c2aa39c67d28e63b7446e87791ea63d843be8f2f02b63da2a39c67d0e1e4fec353864f096e19447658ef70efa3bbc9edc15b1e0d032e17880ca9d274bd438292e31d264f6c74146518ca6194477f54718a0e5332383c6890dfa1c1c05a544d885e5132a28c5f328a151be2ee801909ad3fae1618fea967351bc5a986cb167151be36486c71675042e33f810aa8d300d432b9410a8cf14940bd4e6d86de39b2a2ec3850e0a4e8a9dac02f2769516e02e8088a6631a2499848cb89ba00e44654243807e090aa2cc8ff23ee2062a2ac61529fd2eb6a2a91de97072e0c5d64e5d803639726cfc42d1b3d515e07282dea8ab46e429791889b2b10ac6ca4c698d9231a2a28c54b0b9618a2a26c7af0f3d47f62f985a123f949ee2f8861d24f6485a9fbd5cb0db61e249fb544587ba564265fc33d07a653c2472c8e5197d5106216944aa87b0c9c22c532987924ca2a16c7b904f54d4e15193530f791ceea73873b2aa550ae22582048adf1d542b74dc78c1a371a11fc05f047d2dc60198b70a657110c9954efd87b23bf265ac44919690c6e331831aa843103400186c107f60b822dac6130b694f5e33f93d691f7182c47d51b7888a46daa0fc4452afd5056106821f1299502e106821f16a94e5e1129396a813006400780f085d705a417554078cde1242a00c019001e03a29fac69d0c954fce15a86bea7e30ffc1fa837aa7c308c49f0539d8a364e729f7c51b03594f9e0268550a7c711e4323863d0ec2160a198c2f106614f8611a82dca7a71b0400142eb8a3e0baa986c22326194f460d08d88a78b198c333837aa783060c2c243318d060cc29ded4cd06f54ece226844f25114ea61068619269a087c54e53a18b2a1664623516387be05cc8b1538584624e12071c0e300554e7619f9420a73318dc32286e285d70cfc17548358c5e20d29b0c20d044a4d829c6c22527194e5e106898ca71b08345e5538584660a5276fc2251dbd0dae1068225043e2d721b2c36b06c92a9e0f5836d03e11f0e30c82250f86087c553538384460894adc49c7a45a271c20953818c7618bc3a34d79846208dc6bc537f8b3a16645b14861848a21826bcc6490c6e35e29b8cff3058e43429b0c595185537762cc8c3298e30df43918ddd18e136a621087f910761f141008da906b94cb600d800f02fd4cae306819304094ca621f92132a312086ab388210f794c8e0fc835ca6432fac1038b808e8317ec3a0879ea633333419b91f510854c563de923f10294c4e91f8790a6231cc47174c63866e47d2549cc63152549963309264a607072c98f9452a52b19c43a44f63a52a3d8c68c52958e6e4a52711c3d507b60d1a039c66d04b50086010807298c7388c63143a998fe31e41de8c88829b0ea40a653018442295297ec22114ad01060209342a5f300440078112a5e739f46ae48b3a43e22cc2ee52f1815e0a520a6c14d0e554bbe1ef824b01460a52395c72b068d4bb62fd9284a0ab10842f59054a5d747c442d52b7a56e4b7a936d26d2a2d3bf60cc8efca5bf08841048c2ca593183c37794c4a56f119c9a683e1256d4b1ea9994e6a56f08245ea52b584122ff2959c3d708cd3bd60c98ef4a5631d549234e07888a381a94ac7351a2943ee17e90faa523343c1de8d20a503337c1de8ce4a4eb10743c8526d88460be291dd49b22e947e634c9302a3eb0a8c20f87c4999b0cdc1df8ccca2eb108c3c94e2f82aa0d821a9c1190d3d0b2e93e87c506a60b2a69fd24f282d27be4f78d3f19b61b246a749ef9c5e1b144f74e2f9c5e336213dc43504f53d761238f5ca2c716c48f55161886a104a8a0c2db0d66446e33686da8ddb1bb435187188043) (ReplayFast.packedGroup 6 0x1e1c3c287c909423c6c266c7771e150e0e25981750e0a22ec40d83b7102e4a0c02e80530f121e142538eab1dd64ed41a9803503fa36cc78984d90cda0b64371417581961e1c3c287c90196014c0ba88b1099a23041db84fb00ba032c0298175116223041db93b511764bd49c392e30cfe09941c281cb05ce3bec6f08daf01721ac41c18e3b00ea37c47759331289e155c08e92b9011200c47064df18f123ca2358cefb0f1255b478144cd8ca201749c3867f04ca0e140e582e706a61a9c358876b1be200d423581cb06460ba402e93870cfe0994117945b0fb20edc94181fd099a4eb26f8c7871e06492477d46b182323d82266c7330c5a13343588dce914f229c75f4deb8f0e1e143e4417580a6032c0ba88b18f0e1e1445387c91d7d229e3c287771d5e055c76347e38fae4bd49ca933089df19cc3c4878506de09147ab8dc509de1b8a3e4c36f252905d6029867f25c601749c38175117623041db93b50f924c740e547c9a5ea37c46e084b3094204d405c8f2f1e2e513ca0280751c9505d602e938728e619cc02980cb051e04543c487870f0a0d4c0ba86931ea612cc2748f2f0dc61ddc46492951ec105d6a3987c90d2a05d23e4d47309421a7a1a9c7110fc505d6a3981cb05ce0d4a029c0cb051e04541188eb31afe3a2c0ba87c908e6014ca3986770d2a1a4c7878f4b114e39149b3881b116237ac76c8e34a6cf21c49dd84b31e4d1f26065828f022a35fc779803502ea3a2c7598e3510360edc3e44e3580ba1e249b38f4b0d0e098c13282e70e121a547878e3510e61f843e453678f121e1c34992490e120e14173825e82eb032c14781151afe3a2c02e8eb31e864e1c40d83b702ea3bcc27dc0350f9105d6745805d1d663d0c9c3881b076e4ed46dd804b10e21a0c1188473096612847938f0f266a13eca028deb1c8a05d476cc075005e00c46dd93671c3135c670c81f91b751f26098945a82eb3a2c02e8eb3081e10141888f43270e05d440d8deb076e01d49da8089278636ea065c0cb022a0a72065c6a9019512663aa8f72819708c43338f150932496c6b887890f0e51cc32580cb1dd600d47418eab03061e1c76c87510ebe1d842ba81a1070a3c2c0e987c9129a4cee24691f38c2647ca76cce831e3e4ec440d83b70fbe12fc78540cb9db2032c8f48e051d3d47a61c587551421032e20784051d863a6caf2831101963d9276cc78707fa10143c2875f0ec2155c1c28a111ba23a7a508d1e92661126676c925b022a08c46bf86671e2a35dc5088d670d1201ac6b5840f080a102c346868b0762363c1888d8726760e2c178881b19ce338c43885570dde1262508cf151aee359c3c487870c9628446c78e378d1201ac3c3875f276e1d82508cd6b1ace1e24202840b0ea20ec45088e369e2b1e243c384751e294f260a381d903514f1e0e494a6a7171e242ec84110b9e171c7818eeb08ea47e299bd3eb27594c5e3be87791e6539060e981c91c29150633987870f0a390225dc7850ed612ec77085412701496e7028ee69dbb1e140ab84ba81970bc406586ef1441284620784050dce0bc4188875714213b6608a86a10539233e017864f119d3a4e3b787751e8e3c9c720c5410e8d38fe3c493329c6f1bfc6c34d71822a0a743548d7099c71d546714d718462102c20283af022a0a743338b850f121e1c3258475081610141d78d711c0a3a7c2e785d508ea16347b9838b14871d545214e0587fa37de20287851ba3117c3d94d719cf638dc76788a71dc52e163c38d7091d715143a348c7a7064b7c565820b16591bf61b588eb095f081c10e8c2c84c33b9c3b98f7283bb51eca3a8ed082b71df478541158522056c08a84ab1e1d04560ad8291022a1c141468ed505063a2c75981dd1c8a4bd4035868901da4e8c99893870dfa0b9c1c28df70aae4e2c7a141dd8f12019c5528389270e19dc12f93371e85056e08a92f50e0a0a341418789080a102c0ee815b075e231c33f92e3095e2e143c385cf0baa38dc6e8806d04c239442558e3f0b0a01ac3b493870d26392a130ce410b9e17543a8838b278e161c1308e3f05e250a472544af9c0a38dc7498e5107164e8c2578e3e9d2712bc71f806b01da4cc49c382e70aae4e2c7254e058cfe1e245c2c067154a0e0c13193871dba3b8c173956c918f0a0c2058405051a056c1d7811503ba4bd420787871c62231ca438e8300d2150c24b8e9b0aae1da43498e04918f056c1418e31051a39ec2058405075e173c2ea88c70d323a6c2578e870b0e02bca1148c788ea1e243c382310c9619c476c415b8506056c255948682b70a0c146811503ba1c143c3815b118e4b8c131826505ce0e146fb8b850d3216043b44b85a5ea1c149c38265070a098c17387630f12155c24b8b849bef0e1408a92f5051a37dc77184ab1d9e38d63ad93309bef045438292f5267637dc2558f1f2662155c98b48c782b60a0c146811503ba4bd42558e83092e155c71a948f118d38d620784051c0b0c447498dd7026e045a463c283051a51fa0adce05093e38140008283051a04540ee815b117a4a0c38287891c6a01ac92d88c705e22e16ab68f16918f01ac46383fd080a09841c2845f08ae2e140e881c51e1638442ba81bea4b7103c3c3840505ce0c441308693070a51cc3b48eeb0aea194ca088f0b0a4a50642c58e111e3607549554e358506))) (q (ReplayFast.packedGroup 6 0x19f46f58f33114e385434f862f0ebe4d243b048a789261e1c2ea85cf11ce3a1c035865910ba1c1497a93352662155c8ad87631e5e21c61c286fb04cd20d6022836d03c220c673e817c90373ccc1cdc67107351da62ab94388a8315c42a087690afb1dac127857c8ed3150c2b8454187a23d3c3a885411bd6098238ecf6f1e0e1964715469f809e52622becdeb1e6515c61e88f27049e3d3a2a1c7511dba09822a0cf4f0ed63dba1e8c4bf07a2199c2a0839b0a863bbc79985711c2a04f43b78ed08ae31a1402f865910ba4bd43aa84968a8715043b683d10a8212fc3a8866707361dd49dd886b25063bfc7708543027a14c47124543806a51a4241854309b209ba2a0c4bf07a2199c017839b0ae200d42a0882f1d86002c79b8f6b1b024e9c6e4947910ce04b474d87e128b515c624987870b9e1754781868d11ce38dc73f45418cce00bc41786c1097e17542e386670736152c1e8802f1d863cdc7b5852f0d5a1a2c64d870d0a81150e7ab8f2b0eda002a1cdc02f0f0e1e14115839a8a8300bc77d8f2f1ea63d9401a8657277621ac941858b0e063d841158e2089f7251c362892e89df38741158f5689d33c0c00584dd1b910f4626183d08977103c1fe951a87a3199c01783d11b161ab425f868d1af61db46c743d18cce00bc3c38785045612fc1cdcdbd0e8d09be3c487850db50946791824f8c4e1e143d841b3a69a4ea465e8ab0824700bc20783fd04a6096433682e0822b1dcc3b58ecb1bd63bfa043c76b1ec1014e40e8266807708c43338f14805f093c0d9802f050a014c01d8f0f1d560a047678115010e3c5c09193fa849f00ec0298eab0262045201dc115005e0a041428231039219c4127803a837b016c0de94a6849f093c0988eb2849f04c475187791d7d09363c4870b0dfe3aea01dc231005e0724338828104de00bc1428281022a08c40e4867104a206cc127824d007600d47a38e4500b602243ec8383a5064e9c2538f2684df09bc7708777094e3b42137c7790efa129c799403b8b8e1754253854b06e600d476a8f471e4e09bc01d858a86e74c5c1a9cee10eee3b42137c1af26d639020d9c25100a600bc140828504623bac7658ef3039219c40d9425180a600bc1408285046219cca3981c90d363b3c5c98f0e824723041db812283931e243c3847527e906ce3bc8efe82af1e243c28e0b0db60b6426c8d53007207f2029c053022b045401782811c0a364a065c3fd080a189c22f9364810f1e241284053805e0a1402987890f0e021c33b86850d023d2c7a1876104d21c22043c02f050a0a040298ed500be032c33886731e8e3bcc3b7877b006a3d2c79380870aae15d462e93931c89032e01782850502014c76a805f09261e1c2e785d501963bcc01a81571e8e1dbc7a580870aae317443987e10116239c2ba81bd1c89055e01a802f050a0a0476a87890f0e1e1494a8747048a0ddc2928e190392022c3ec928328d2120c79f84d90dc5032e017828505023b543c3878528e61a6c7498f4a80a700bc02994730d36032c3bc877d0ee63cdc2a08f6a819700bc02994730d360a0425d8ee280a700bc140925b00a600bc14080cb02ae38147b7415780be00bc3c387850ce2055c1bb81b3294e1f6494187470a4a1ac20d9c23f039206f470a8dfb0afa1dcc71341578f0e1e1494a40cb80a63bfc06581af03a607240de8eef1c1a38ec2a292aa8197014c77f8ea70cfa017c0ab80cb18b9055e43988710fc22304045837311ba00c46d78ef71c1a0ddc13740cb8aae00bc0658e3b290a1e1c34d83ad0ed1032e2ab87870a864fe47814053805e0a0402940878f0e4fe2029c77924b500be08a80cb00a6021c6b3802f1cfe06cc741823f1d0e1e140ab8e9e836706cc7438deb1d2e0d4c3b58e9a86a71e1c1c141b388ea1e242ec84110b9e171c11887711d3647e43388352805f021c0658053005e3a0c2e78473046219cc2e387890bb210448fc8e9b1bd61dac74b402f810e014c08a8d6709663a1c0d9802f0062368c70084eb03820d4e3bb8e968367021c73c81151ace04c404380cb00a639e408a8d6709663a1ca39828f0f0e1e144188e8f09d21ddc41a8e9711924a520bac7871b95021e0ba88bb0e0a045406580871ad6014c6f58d8b0ed61ddc6c78d7b03660e141d1874f1abd06ce3c381b3249235dca308d8682eb0454065808700a605d46b98deb1b161ddc2598d7a82eb045406580871ad6014c0ba8d8b0ed6363c1a98d9287071a642b8875e86a71e1c3c293fb1b0e1ecc1ea924882eb37ac0654087819637ac02981750e0a22ec065808711620d4c40d83b700ba4ed43c487850ca20e0c3b58dc509de3d5a1c1c05302ea1c1445d838300ba032c04388b1092a0d4c40d83b7276a21c49988557073613ec3b1869307a24b341378dc089f71e243c2800b1b9213be16c8e0a87371e2437f8e371ec9021e02980cb1bd6229c065805302ea206c1db870511760e0c6f588712662155c02e93b506a6021c3bb8dc509de13ea043c5d90b9e171c2ea808709663cac137839a810f51cc249805301960a3c1e8824509de1d8c3b5869f010e002a27dc26f1ead0e0e0ba87051176206c1db88172506014c065838309f637ac38e8ea71d5e4e9c75f471d8ca201743e480352822529c9fd83530b363cbc785871d1e551f2677f87771ddd1ac632993ac89f7) (q (ReplayFast.packedGroup 6 0x1dec793405989660002022cf130ab6002a01dc7751e9500e63eb945d0fc500060228001007200ec08a8f0e807700ec2618d768073000401c8045005e01647758f0f08d6195c333807f027a37ac7088f1b0cb2217435686770d161a343488f171e3e3a0c357871f045e1efa03fc0451d9e0944785807f0d1a1dd478f407f808a199c01c802f0f121e1c118864b1d56278c38686ff1e2d016601d80011c7e3d0c77980350072195c017840f080a3acc4658dbb00b2021c366807f297e0c52043ced51d663d0c745868305e21fd425381d31e4d0166000803b1d6638fc7a18ef31bd601647a38e8b00ba4e1c1c188168003011400080871dd638fc77d40878002021c085413f80de37b2085c045021604fc6bb8ecf0982056a09fc789027d042e3c4810b027f12ac9998d86821737ac0228d771e3613042664087810e011404186a104a2131a043c001010e37ac71f8f611ed2093c3bb8f2e819701740854087894e11d400087890f0e08c404386770c9619c40918ed10ef2206a043c6a10072193c0439283117a1a9c388824d0d32444a043c0390c9e1e2404387110d4e23041db80cb26663cba065d3a702ae074c9ef408788ea1e243c382311d763abc34a93a70c9619c475f40018072193c38586790002021c06588b11d4e35ac751803502821a9c94188c1076e129c757877728321f7c75f802f046219c4115813e82af00bc7658ed11dc250641158e08828319e4385864f0281032e0228eaa810f01142558eaa8003021c25580870cf200e4385864f046200046b986a711761c140658e7f039219c425387c881970bc40e54059805e173c2ea869d27aa01fca6483a1251a129c2c34001810e00e4327802f1196032c02c8d531cda362c0009283117a4fea000c02f02ae162c3b580011b1e12540d58d6682af129c6bd40598c9e232c38586e70d8200bc3c2803527f622f445f88c1250620cc1db81fd00b200bc20783fd05c219ac6e286591b320db439240cb8072193c4658087005e4fec45e88bb11824a0c38283b702ae032c6a98dab006a06f40fe8d9d04ee0b9c17886cd1b4509de01c86c1005e08c40e58da303924a74253867109d236dc3b68dc482af4fec45e9283010e19e401c870b005e171c2ea946926f2356c1158c9b094e152a065d3fb117a4a0c043802f0196129c6bd94190a5e356c1158d8a81971e1401780390e164fec45f8833117a4a0c01a81fd0dce021c46083b700b3016409880ca827f072470040cb95ca1b2c56e86fb065d01662078405023a04d4a2d8089062a01643668dd6810f00e432780451dd6232c6d993fb117a230494183b7010e35dc01a9469027e032c08e8135011201646f2413f805e39b478d87770cb23c2c70881e506da519a065c02f07fa1014767845f08ae04c456c4087808a3bac017808709823c2c065941904563842065cf0b1d9e3bac1fe84050b8e175478d854b08be14bc22b8c86810f011477585c70baa11a478d86591c2212ec260854a8073011401c8f130f0a014c28387b11e4500e601787890f0e08c423a803b010e3bcc79f8d810cda36ec0e4864b1d6600e474586770d2a3d0c17880cb022b12ac6bf40cb825a0174a4140878f124ccc043804504623bdc33681152715021e23a87890bb210442e785c70462032c09f92cd27f619b40e491f91dae3d946f58086827f11d43c485d90822173c2e382311d6e19b48fc8ec30a863b1c3b8857c819722f49418653094e12ac065866d00a6055c26c803525ed032e0178f2b28321ddc27740538f121e1488d404580a6163c1cd80cb00a6163c3e480530b1e17542e3854b01960f44249802f027e131c02284bb0eee19f43c28e252832217497a8f6f0f62501428694651c9d04fe13b80ca82471ddc2a040cb80a6163c1e88493005e173c2e385d51de604fc2a58f470a5e131c065857102461614722855d192d15c676a8f4707fa102c70c837d06b231da09fc0530b1e0e6a091c04525c1032e297865b0b1e124c2e787850baa12ec70c870310ba218c97a87f101961614722855d027e1cdc6a240cb808a00bc20784050196076ca328e8b02724cc428681230aae069c1e786fc84ef09dc02985418efa3b8225dc02f0d3e0db441a866d09761c9213bc77700a5032e0389465073e04dc34b827680a7014c2a0857101961de476840cb8ae2150402980cb0ca113ce279884e8197014c06546518ef23b9a2a0c5710a82194c32786511dde4f6c77b45419036014c01787870f0a1504338822b049e1d1c2928f071dce38ac01e941110ce1f8438e84c11b251c7602f93c680a7229c6f580530a83093c7b74053914e1504029824f1ee5099e3c3869b0fdd014e45383d10f121e1c12788c910e219f438e875f0ec2155c2ba838507422374035826726621c0443982e700a5237673f8e011c621964034937c8e3b229c127869b1d3e1a4c4538deb07a2093c464887104ce0e143b185570e3a4cc2133c8a71bd6093c46e806b04ce4d2c38ec71d10d5237638e881684cf01ac4538deb0ca219f4127826711ba1a9c45e871da5061c7246ec6f31ed121c67798e190cb2217438292f511ba19dc34d86931d163d0c0359331266a155c438876291bb1e1c3af87610aae0e849988e8a919300bc34f836d03ca18bc1f283a11c6e3a7a453c54107a2124c01787870b9e17547938eef1e6e) (ReplayFast.packedGroup 6 0x285c392c2a3063e1fa238fc7fd148e10ac1ed845f08020ffc50e86430c7a18d43238cbb142e1c043b08a050de21d5c18f91448e3b1ec4232439b87361502381c3db08cd1bfe1e79448893310ac24c439b8736014a375c5fb0aa51abe3aa923d0919196e54b86350c8e28d43a48737078245f21cdc39b09d724e410489ac8737191c31a863d0c86285c275858f02aa196c5438165146a0f74ab28a1d0b5602ac1cd8a8d03d21ef428987550306552232dc5b109d5162e23b84730db2039493944eb80a613ac4d681550c6a191c239858b0692059454387490aa1162e51a83dd0b1513ae0aa84eb150e196c0b28a348cb718f431a847508e61abc37583df0cb51bae49c81550c6a191c23992fd07ba28d40b28a870aa213ac3a446af82aa47ac4ef458b8b1602ac0f9465b81561ab426344eb88e611e42fd854c89330cf41e7837c865f0cf41e78277889a0eba0f2c24506fd00e601c921f04ee07942a085ad08e63c14014801702f238a429a89a3040e258a13bc4731e0a11e40ca854b1e7214bc4d1820d150d079601c921f07f6100c13b832f03ca118c2d98052865f11cc78283fb081211e41be8e290aa60f7429a8a530416268a13bc039243e0fec3cf84731e0a11e413b8e290aa614d45458737145909de014801702fb16c40bf403988160ff40008277007205f419780011cea11cc78384791c56154c275432f800239d40f28ee706ae16ac197417d870207941bd403980721494014801708e63c1c29a81791c5500e600083fd081600a400b803902fa28b40bc8380807311cc78380011cea00fc32d84790aa612641a493bf00711266014801702ed0cbe31e86470ebe1264518417d800239d4014801706920d6c0be8e2a84ef11cc7838479032a152c79d852f150e09dc79d8195150e11d423c86af065d1b3623b84791eda3dbc2ee46af8b0a06849f14651a3e248e20fed2d50c39065628685070ca21abc4998507004a007c0fe81130bee1e14321863d08ee11e42ee86ff0c2a396449a89410dde24440ca86430c6a11d427a802f0dbe4e6c9ad891d020a4114825855b20b11abe0ca84c30d5e141c00b802501d6009400f81130c8618f437f86770dde1b3233bc6771f0204947ee4677825604847c8466b8c7a18d43564651803e005c9a0800689f713ec09581311fe913ee7da812f1efd13a609081251efd10f67c7812b1fb5090e9348e471aa235520fec1fd048614344a0424383fa2a6c53e86430c6a13a412185070df61b6c5348a21087a282408e8017004a03ac110927114b913a60fe81950c7a18d410d865112e1090e321863d0dfe090c7e78131228d090e33581311d763ae427441fd8c8618f437f81950d42141c0fe8a8114de130c286860f0dde251c27d82430cd736146c384e889f73f3c121c131024a1c64a7b887d11b507f632186350a0e1b6c31e86ff032a1a840fe8a61098614343628933000a090c2748fcb0262450a121c6c508ea11cc0008d831ea63c4c77b8e690262017c37591c10cbe22244358423084e4abc12141fd804a0654321863d0dfe141c31a86db0e06007c286811309861bbc27d862103fa19ac33b8005243d13ee8ed8fcf20b6049427d4703802e009431286ef23b6130c2868fcf09f603ac09590188cef000420786ef1ea60b7433b46cd84122672328c0af0d59076e30a8582832b14340ca81db0ca2119a357c209136519de33b8a690d96282233bc6c50d8e27e2335c025003e044c23b847909f619ac4cb8a6101f22702335c6c5150226e426586ef0896196607c8dac8ca3076c0fe845f0806101427441fd87f60ff427441db877611d4014801f002e11cc263850d03b602c41ed83d50ca207f430a93e28ca3007c012865102261d8c32c8969134e083c49a46598ca219dc335895b1316290c0c386588cef244449289210ce70cdc77a466b8eb219640c481931299196684f81292045076e1dd83e107ba0f5c0ed865112ee272c4eb89d9122a20144e2425184a24492328c47508f2176630a85848b17082449c457d8802117a2b9c44f261115c6a20929a8a870b0c05a4541a82a27d2277c2c1200d13ae29a835b145913a623b84790c4218942ee44cd87a64f4225dd1f1196912562f8952b10310f4665a8a768737183c53b43838e6a49ea1a9c42b08c90cbe2ca8a8484ef16744b14251a266159c84e424f8c5e15ca126cc7702be2dba0fec1db1ab907260e481d3826204a47c541c9a05e04947d941bd884e1b1c2f18790835719a43ca903a82b71dcc8ca4157a4fe18720a0d38d1ce501fe233845f00b310bc3d8405399ba264201cc03f282100be2fb944c800300bc0008e8900fe08ac1b78053094212d425b947307fa10143c280391ba2016201cce091daa35bc767947b0d3639ec01c9452827b3b9c02cc77d1e9d014e09e8507005e01fc11580591c2a0004744836f1da251cc33b84b7096a12846bd8f271e16014c720803100be3cac045864f076e23040ee86a70d261c2c797413d80b21e140a0407f80b200bc00086730b8e1e142ea807f0d3e153ca38813d02831ec479d413d805e000402c807f0ce61a7c2e385d50a9e51c425a94cd09d635c43c28777022b1ec47b7407f80b2000425a807f06a63b5203fc001096a016408a805900fd04563bc81231e65042e6c78d7b0ab635da03fc07f1e8d021e7a38ed500ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f4c20949c7946e1cdc54c49c594661cdc54a49c192861cdc48f49bd8db210d49f048d1a72e23424dcc9b9038e073c0e88f98937326e47df81c51f3526e60e681c320f126ce4d989b9036e070c82f49b993663e6c0d88fa09367071c0e781bb1f2d26b600e80270349269e08e899104422632192c3250656281a4d1ca0714f20b4450f44e9841226ba21ec4e908792676054938484ef08cc11b8276932f005401180e904f6399a4c8c20b0412249a4c5c9ed0e6e282a4c0c9570e6e25ca4bbc9ed02ba25424b8c9c312db1cdc4f2496994721ce454449638e6a28aa051c0a3048e0a52179c74505e525763ab8b1e92b7256c8ae876d22e5256e3b787752369253659c8aef15ee1b1457c494780061b0477643838b320e0a14bc2971375250600c800f01d524e60c983c10eb2110c90d493582e647f2499c417265124be331883e83cb05cc0f2439d85564a4c187922b073a0b6a495c6fb29a5249605481f285a70b4c16b8412871b0e341c490f88717427c1c590929243029404c802a923b02e4024801683031a4c94286b30301245630a941a816f06640ce80e2802f005c05b4911802e32a2485c017138d1d0600b874091e3005c4784037802e00da47dc017252d1d0e00b874291d7005ca9c48dd802e4cfa465c0172649060600b81808c97005c325402b802e00aa464c7b1256d047e08f94948e7717a439d44bb897623b2448c7870b9e175447381dc903748fc24647f58f0e171c3c285d50e921b94337854c8fbf1b94807854c8f931a441458cce8dd7081c5594647803e4c8231ec0011cad15c60008d671ac6361c6c182f10e1a0b0c65745458a8a1bec3778cfe8a8b33c43788d4084c31e1c346875e827b3b9c09e8b851ee61dbc3ba8f6f0ae23cea09ecee700021e1c1fe878508163d3c09e877904c23cec7b787611bbe18bc2a2457180021e1c1fe87850816198c3fa8e848a8b40ec2a283788aa7145c2d0854a8a83005c17082dd01724a92279c2ab0616114420983b9000601d436080d905b911d621480d72495101e20383f906f1014e0298b0504162faa071c01701ba038a126c15d04990e7600b866d006d036600b80d9000d06560f9839d03d500b676f802d186d014e106822517c1007e106821f16ad005e00b8195003d005e00b8052832b16cc0ca40398c16144c2ef861d115647c444887a509e615a2014c7350bd223ea00fc029003e005c11087c88053007c485402583fa1ef200fc50d0a81005e00f8017007257944658888803f00e401486eb0aa615c44648017085a512c40d801f004a046c37887df07c218f432387612bca11d4822902920b247a481e481b8072206c465c5710a81206e01c8029041a23243758017085a512c4d986f11316579431e86470ec21d5c40d48c98072260401448c186461124a7744eb889a13aa45fc3cf257d22c630287bc8ae3005c21695e50c7a15c422782ab2466201448c4571802e18f400f8570914f40dc87d91469113113c92b4871906a40d2433d1e3221a0bc48a44835a1f20bf48a24833885a48ca40dd14505de44223f0c1fd2a81005e00b86eb80721502335c6032ad518d6377885a89d70f3ca464479a5aa55aa176c44926a5005e00b803909d600a200bc01705da206c809401785da02a400f8017004a10bc919850910650bb631e866b085e512c31a86ad0c8e1d8401c80290a1239bc05585e508f20bb42c785ab0c3a1bac455800b23e21f8441a923913f920d636489d08fc35504525466b8a1202ac23c8039005219ac176858f0fc111e601c8479005120ce0788e988fe71b243f9481b80721ec232dc4cb08921bec07d8dac8073065431380388c47103c32d4039832a188c01c46cd889a566201cc03909ea1b043c281950c3e000c90f4039832a18d4323861f007216b43a3403980721b32402c3d7246d1fd647583788dff10ac37f47f1a6ae3c723f7c25b053d1fa698992088fc71f8c3f491d50ede45ba3f4c76b0ef246023f1d17f23ce1dcc8e947e1937a274496e89e68fbf08344bb47c99256086c4ae47bf86521c5a375c7571485196e00082dc8c870f9c40a46078002103c1fe82dc89d70834275458b883a205212bc33d04ad154e10689b289d7088c48844798c06181c4ce43d18bf2154a014c3d10052295a239c75700150f4622a8052873717ac39c921c8053191c31a863d0c86285c1e883bb0cb628742758a3508420e6c014847313be0f54523833706c2366c41c40298052005c0bb83e113bd11de160820088e711cc23c87310e6e1ce454b86eb150d0f4632386350c7a190c50b847707a22a5c217865b143a13ac51a839b0052005c38086f10f7e0c8c49c858b14c617bc3e4896d02ee0f2c83e47c98cb6287422484eb146a0e6ca2589ad148e482419b83c11b5223fa3dfc6f1146a0e6c014801720de44640bb83c12882291a23bc3d1152e1e1432d8a1d09d628d4210839b0c8618f431a8029002e11dc3238479140a096c50b831f0e021124378906f22323ae486b817f069617ec9a985ff0bb91c7e91f920887a313ac51a85f10cb6287493388ed23e20f4232dc9df0e3e13ac523844f0c7a191c3b087570cb60f842a0465b88be10bc32d471f889e0f5403f44eb8856277c1ed933913be1c0c50e89df09d60f6c321863d0c6a007c32387fd25361c7c54b85410152218414a8a050472) (ReplayFast.packedGroup 6 0x113421b83f5046608c4160802f038a27b44bc89f114061ce43ab954113fe24044dd85fb108a1e7c666845b25e225420e2c731058200bc08a844f089a0fd416587a30bf6071414b42cb8582192408a844d0c7e1d843608731005e113c22683f5052e0b2c3cf85fb038b18140e2820d1305071620f87391432071451f42cb889a113c398802f052e10dc322863f08b64d1c302830314922894507831f0f7a107c15182cb11fd0c0e30282310eae5504481882b088208cc5068a3705460c7c41a830288831d5c20f83c1283e447415c90e2852f26a45228a1b052e28ca1a8c41f283d0b0608a844f089a262c16083510d82113420a84410c26516487743518c92113431f8761089e271c23a86c706a111d651c89b5149a288c309841f066e0bb2220c7371449105639b898286b3107c0e2435180161cdc3ab8a24858328e44da8a4d14460a5e20f8613038b0a8ca0f4115838a1e141fe871d022a0a5c31b81c50f0a191436e82c10a0e0d62160c6370c921e143a48f571d6e271c194850d1381045614b86370c9207143c287490c8a282c4c581150dba281c7ab86c50a0e27da08ac2970c6e19240e287850e92262c08a4297a3da0d440e283fd0c7e192414b82c70582244c22f83cf0ec227244f0875706523b0a163c3db1e610a5e2208296858307141fe84650f0a14343d842938c7e18dc35683db04ef02b49c241c5838a0054011801d046a08dc2178413000e03c428489d083f725d410689dc838b18dc32481c503f60a4c23a842b05821d2400a8231004609dc4c082c70d8e271a163c20713690b060fd82c708ea10ac20a8293038a18dc32481e70e9211dc16084b70aa11b8e11192b688ef18dc3248749002a08c4011827784ee04e4074447583f608d400e82370826001c09c89d085270b1c149844187ba25ea149c2c703f6071431b8233002a08d400e8649046e0a4c209800713a21d24099830f13d6262c75e8e9505de37ca20ac015004e07840bb429388ba281c31b86490e92262c8a5871123a60a4c4dd42c783f60b1c2618297846608c414b42c7858e117a1acc35915321b2453543598d961b1c53242c783f6071421582c70d8e278436386491e623a1400a82310046271c13b80ad01d10b1e4f284c31e6109de13b82c7058a436213bcfef05863fda0fdc1c503f60d64233842b04ee25c431b864904621d244dd835ba2960b0c87a42778c6e005401386490462041c99e874904ee262c4c0835b20d20b0c83a435b86b60b0c0e18fac86b7070c7de42778462452c87a827721190d660fd846484ef0b0c4bb41fb838a08d411b8277082607ec13b845f002a007401391ed020e0f5499e81a325d225cc4ac89571d2225221a8c63f0c6e1ab2160c9690e6e258a13bc45d270a07ee4f289bb0d8e27820e2c003245a10ac4eb81c503f611749c28477270a270c31f82330c9208dc13b41fb885610540fd81071386041c4b6846707ae041c4f289c90be21e4c47691f1220a274a0fdc42b03f6009c00a817708ce0eec20a835907aa11d44ec835b058225cc4c089590be21e4c19b88ed11e6210441e8ead12c2221c4b2893912910b0632286370dba057431b86490e920054011908920da27041a882c1088111d6013801502ee191431b82310046214423a891f13da142c37180f1144e035c7f64851846218dc3248749130243d223ac6370c921d24118815d20ce41944e0835127310d6621589c313ca26ec4898475129d07ee23383bb0856105431b86490e920d641ea885103f6191431b86dd23bd2146519896b138a2a54522815d0be20cdc91d435991f227720fdc21f13010716001922d0856275c20a81c506b207ec42889bb015623e44a789e513ba11d60ae85f10e6e11d428589ce91f3087c4a74851815610ac4ec41fb800648b421589d7082a071422e83590776005401380a907aa4cf44ec86370c921d24001922d082a1914118835b03f621444c0835102ba1b8c8324851846243d21adca0b12ee27c42f883370e6e48ea0fdc6450c6e005401181fb13020d6c83a82c106a21b8c220c0f11fbd0d4610f850b138907ee31b86490e92000c91684150c8a07ec36e913e83f718dc3248749046608d415c82c1203604cc187908d06a205744b9895912aa07ec220885111f10d6631b8015004e1924118802301d2247c48b891307c24cf44848749138205747f09067058241c20e2c0150046071407489131286206447b87d10be2245c48f86450c6e19241188f310dba3a144ef89c106b1277e870911705823ffa0e2c6450c6e005401386490462071423b8f3101521b74742817722e6438483d835b13b3255c103898288ef191431b8649138627943a487370dba45ca0e2c63f0466192411b81c51e62270c13bc3cb0782253c4e48277279a0ec21acd13f21da0d5423b41c58c8a18dc32486dd1d0a02ac00a802702ee071426289d8838b08c40e2895706aa0d6487649d9846242144ec81d112ad276683d908906ae4192083c2330462041a4ebc003245a10ac00a8023023a03a431b86490e92275c4ef89d9025e271c80849df8c8a18dc36e49d98c6e19243a480150046047407489d893af18dc3248749002a008c08e80e90c8a1b744eb89d99fea44fc066898a93af191431b86dd0c921d240978329131640424e8c015003a008c0748006939708d411b842d27c2)) (q (ReplayFast.packedGroup 6 0x416942f38b4a0bca1acc165073508ce35582328213172c0844331818e251a09fc043027d0c962d0891485eb113445f42cb8be6154a137c66104dd0b26331903a858f184ca1541fb880207ea160c0011cc50a5e0008e7085270f04752427785fa3582121c60b236d08de1f482c884670f7c5bd41098bae0422114c00106c9085e11192de8427110c66641fb881e23c20e2c51b0a99068e1a181992009064621a86d929d1009e0d18991004e26320c7c4bb2449044614b905b05de442a075c78522c100763228637046a08c416d818f27c1005600a801d00471434468401d803a1ebc00a802308b609dc0fd40238f0a272c083401d885e119401194db0c8a18fc380844d0c9203ac4df89c90de20072075d4db089a191431f8701004610dc32490130e06119c3b083bb01d6087c10389a912fa261c4c1802f24221d5c21087311d4903ae4aa81c50de24792011c9af13c2404c103896e802b00540118191124d008e00a890d0046083449b40238f5e265c08884f50d820054486842f0f0a18fc11a8649046e03ac484959d12461d843ab8f710826113c011891a81d70054103890c8047111c49e861329dd00763b091fe802b005400e9301023a08a4adb401d81d6085a00ac0eb023a1e1400a8235003a08dc01189a70f5e1134217959d082611840588242822308d41188217022210d416d4023abe20074011811d022603ac3c28233046a08dc10980070626085c22991610221085e11a8231085e0b6c0834213abe20074011811d022608cc11a82130632113c4d34213934e13d436084e9041225f44cc84492aa903ae08e8015004603a44de80ea8347068c4c6890d045226a20d1c1a30432085c49341a394aa085449b40278346082c01385a908aa06444da86150c8a18dc00a86490f6626bc44386290a16267c3a393550db6264c3628bac8347087410589488323082c110890c804f009c324863f0ebe08cc11b81a307760f241da83b1135a0fd40c8820b1305064611b82310321068e0d1820b1369068e0d1820b1349068e21f821d0eaa54640d188ff23ee485c10589490e6208c44cf841502e60f4c1bf4027887e009ca8c8a41220a29c2013c2210416087400e802711fe47dc4a489b5035a243490b9251082a267c0b985af03d602a44ba41c58eae25620d1c5e90e6a164c472419186f205cc6bc4161866e058208dc6050f55045615186f1072104460888325122e0c9c49e4111924e296419489f2820f192408a844d0c7e1d840888107089e10dc119801d004e046c1ed83dd034606444ba8613137e253c3ab8185212a0bbc1789574832325d44a78757030a427a08dc649022a113431f87610222041c1fa8233046e08c41bc811b03224e140e281d983b2084c1c5909884270e4c1c690f683b344741c6909e838b007401381d50345064631f863704661d5c88e838d078a427c4a781d90d5a444a08dc115089e046c4df89bb063e278208dc107058e04542278293023606444f483291235064618f8323122d046e4d1893c8223041c08a844f089a0fd411b823113e2261c50789c907b60b1c1bd837902221d140c8811b063e292208dca3f270a25642cd8a0f0c8a18fc3808a490de2131489741118c6e19243a3817305e9041e08a844d020e084c4e44107822a11342278213141e27c4083811b0f16071431b82330c9208c43a482c108b64e1497880ad02210b0621382330462452c887835b05e21c7c3c6421382361e2c0e28115089e1134322863f0c6e192438087610e92191431b878b0dba084c4f48a1f0d8e11ca109c2330eae219a083c11b0f16071408a844f089a10dc4bc8983130e25f408389870c7e18dc32487610e921d5c8a44107866e0a8c213831d121a041c4a483bf1092109c109411b838a0454227844d086e046c4bc8983130e25f41518337083e25d40c88949077e2124109c839042506461f0823304624bc208dc1c5022a113c0c8811b058227a208dc191023604460138115089a00740d1844f0046044421b863f0c921d841658923041e2562165c233059603dc198831d041e2542198d027206a0e4c80e42cb923e245c48487572631064608d8115089a064410489228323192408a844d0c7e1d84309811b0596113c00e8023022210dc22a823306b2247c48b875707820cdc8fa88ff1086365c3d68397072a1b9c0c8833110e10d663248115089a18fc3b0811b0596113c00e8023022203dc1ac8323063a281a1acc75720690b2e08a844f046608c44df83e125e1046e0e28115089e046c4f482c1020e26fa160c44d089e283c5068337086e25540c283bf0582210ca7242c1889a113c50783bf066e107c41d821382ba0d82083c0a9020d046e1658115089e113421b821306b20b04324863f0ec2191431b801d004600bc3d7874d110e1c2408d84411476290437d81050eaa4162220c33723ea27ec1818a0086b318dc3248a39144a00bc3d7874d110e28a451783038df60414abb4213842608345194213822a113421b821306b2404c1814359822a113421b845b133a0c0e4e4833723ea26ea160ca0b18c62932109c2c118c6084a165c613022a113421b88ff059628943ab87ad0df628a2165c115089a143416542f5840e2562165c613041a280c1ac8a448427280c1098950858329141098958852f1b9c45382f505e240aa0e2c731022a) (q (ReplayFast.packedGroup 6 0x55043ab83c123b923ee22388f9820a24aa23cc47911611cee46e84128b7b16f439d4161877e0582478c75726a25502475c42f2895214624788750f5e2142203c4072a0a0dfa472c24524420b7c3ca8c6091b709b414c4831808620c2167c0d10d920b3a468c6f326e51ca6394814f0a4522fe36a86d3020d1c7637994f6891f11b4247871d041231441948be88f8f1144ab8471d8e3a11b443a842d0f8e48cc1048bd29173494c1a347c7891e11b410487c691671d5c69348a19b7e1ea241ac75718f91f8630287e08f8f2fec1918c508e4f045c81a448f891e11b41048c52891f11b424788b304122fa49208c3e8daf01bc0d6448f8f8e21d4450844f10a21c74236842d05565594919848f01ce394c34fd24f04b2488a247c42d246e0e34919844f100a5594155927105b6002436b82d32a221a7c393848f10691f1e23688b901de1b843e388b2917321d4450844f10a21c74236842d0556559491b8805246622fc1c688350b5e22e44a0869701724d0c22993e691730aac216927105b619b434f8e890aa1219e4a092d0906b219c45c91488f8f20d43e38ff4917f20a473b46f78dee151481848b984121b6a450c8510a0e11b445088b384123142450c42904122fec9ac8c3490eb11b41108874891f16bc247855091030f0c909910490eb11b41048c2a90e310a42f886c511422052436c3c30665219e39b87351a25214623687010412313a3e0c85726ea22e2316c7c10c591bde37b8bfb01f630fa41ac0cf019a332a3e3c6c50d8e332a38ec71d0e862eea235ce61187d0036235800c8c5b11ac31647c188d61f1a3c9c46b0f811c7638e85070e862ea42f6846d17721b14067881911ea21ecaae8bae87d71bc4362832325b61c5c1f583e724011d0e10d846c8e8312d42a5471f8d8a17b4321d55d10ee21ec8f888f50c86493237bc0f701f233c22ddc6f301f616ea342c6f70f4a1a1427e471d8e0211b410d8bb68e13180c5d74441884e1102380c22308d91b6e3ab8c1c88e317b4472446d88da2cac1058ac888db11b423887af08ce2b241038aaf07c22b7a238cb4d0be210a423886db162210ac3fe923107ba2c741ff8ac92a6223fc8fb92510f1e53f45a046db9592489447691f110023a449048b1d0dce1134a2583d707ee0fe42da8b4b01ea482c18a8b0288e32abc1038ac888db11b45a4446fa57a48fcaa0446d841a2b22235c46b043e089410685e508e211bc4c7894b0c0a571442688ff11ee55044c4846d136e10a49129217257a261439889a1085632fa236c46b041a087c4a58225131e11c423795c511fe55044c483d7085e4ce44bf88b1136111ae23589ab089611b231bc183058d084e10988450c6d11b62358a9108da29d232cc60325b918de480848c8ad717dc3d78628873718541cd453990a6236a235c50d08d611542b589310c1e14e2236d24d110611b22b5c22108d513fe42586da89bf11246d6446b89fe11ac286890e88db183c236846f0dde13f2235c4ff0a0e11ac26f84f50d8226544cd860f0e0115a62d6862889bf11b42378a4f14a2296c30786ef0ad613f2235c47108da11bc2b4846b14da299c30786ef09fa17c4a40446b88d611b423789b7136217b436286ef0c1e137c80484fc8ad311ac2378a7f14be15a453d44ff89fe112c23785070a1a297c5338659125913fe27f850d126224fc309846d08de18da29cc46d08de24c4494893f0a72398231bd2070a731bbca6c44ff8c2611b4237871d0a7213fc2b5c8810bde18da29cc71d0ad614e453d8709041e257a384c5f7042a2944ace87af0e1228f43148a150c2a1bc4abb8a728e3b15ac07c80f7142a083c4af8709042a2942384c42f24662752380c47108de17bc06794a28db723fca8c468f815607aa32cc6ef0cb115ae2b5850d041225122e0c38921fd15ae309850d0be211c423788750f9e15ac10489308ad711b423784fd09fe03e4377893e8ad31b1424a45398b1e169c2d9853912ce1834238846d0eaa1a3c2b445398b4e16b42e0888b0a72163c306856b0d1f49dc480953c8a732a0c2f585388b8316b42d3858f112617042db856b0bd62a0a2e0c5ad0b4e1704308860d14e51706449858f08e211bc2b58a830b8214e62c7846b08e2057c29c456b88e211b40c3856a8c9710ac99746498c9203ec07b8c428c9333d407c8bfe8c8b197c1c5463f809600aa31bc46f08e2212a2f1c719248648222b7c5f70f45154e0248f4d02f1106620c943c8a83178ca4595408a3711441ea941c89db013c76944e987fe48ba020c139008109d60998d7c802b005413a4345802a0d12262c015123912ee00a8920816f005405b4181802a060223bc0150a81038e00a80e2802f005400b4475802a22ca239c0150e81114e00a88fa846b00543a14231802a23aa083c0150c9500ae00a802a804f082c561402384062d9a00ec4492419005600a801d004e041c2168231046a0b7422984ed1ccd00760118107085a0072229c235046221b408344418d8e178c8fd44158a9e12421f4c5e329d6539a1ced1e12a790e6e28b85a10b0d01f6347807d25190e4e063813a86af1e540c643078cba00cc5b88357060d0e361eb8762871700d499b4365806a52da1a2c1f511d6508213ac45105560c3c13a8785086a0d1447581f51dd10d1621a878508a20aaca10834507390d6e305856e85a7) (ReplayFast.packedGroup 6 0x1944104887116c1194654e8aab085226aa1f7c4230fd10b4e1e0926c859f182c3aa955b24f24af2081c6cd0ebe040c46f848f0ca20b4c4d6842910e253d447688f523e2208c1d28b950c161d543d487a507de1b9c5b982cf1eaa2df24d6c871170d19463aa94f511da19445554883a472220ca7b49ab8dde1fa21cec73708460e7246fcab504122daa081c1030d9b2aa41048b5e82071d7c3d781032a02046436688de8ebf4d7455946df953e08245aa4103805e13d433487af085e093c36f86410ebe468c08149678c2a169c2b548df8ec6259c8f287551379040e08c810317722da45c18bb3171a1d5437d8105202e4164a0488de8207259c8f28755135a26ac5b28103175d14ee289853a937b1d5c5cb49bb8046143406a44ff8bce13fa4dbc50d004526be37884cb137525d69a789b48a03507c19b957c8047008c28742d38bda1b141f581211b69008e37e89b1085a2ef45d589b7089e0aac91b83bb0bde2ec42658023177e1b1421494f5000623cc47a883d10f6557406381f924e208a416d8b91047225d41694023a46e0eec5de860f0dde26bc4808903108a1f3c28080f50ae6005412e8b990eae008c11649b797562ec426589b6937704146d649b7977a2e2c5d884490de636b40828b66936b1d5c1e089a7066e53b24d8cbbd17562e0436485ef01ae2ec4aae887723e226be9038b668207184408149ad8eaa2dfa4d5c755171126a62f9854e933b0a844ce44ff8a2613fa4d3c421283d230646085b71b6926962c285890a3a49246f749a3886a1e8c7218e7693432e7c0b28b8e92cf1bc44b344df8996137a351c6a3092d23563aa899a8cd70e940c4866a860b0b7418287a2817702ec4ce41878312061c55f4853848a35d2335c75b2a910d9e364836689170e946b68bf2850302b4335424b884e11ba068c24b053d02b61b5820d043e02b40ec8a9d16ae03445b486c9091502b610f820d015a2684140820d043e2da410f820d16ae1b2406b848b96c20d9e30285e10dde56f443b887923e222b446a92390c3a1dc43894281855610bc5b48605089e1784429861d0b1e4dfca6d92370a2e17ec1b3927105ba1e8c7368281026a15ca1b3c5fb0d821e54001854f0a9603ac245836690a722ac8f8954116b6005407a88530dde2d824d0c20d043e26845ab8b6b16d206f447a887b0d8a035cade8b60934302b430c8f44933f2fb43658c58904b1bbc412499d88a24cba4cad3dd0dbe0acc188497d821a043c0154975866a0d72429c8ab250e25d44ca482d89b60a62412c0f512e91106379831f088119ae10f866a8d87109406b86c901e62094ab340ad843e02b4335c20d16bd0e2e22292c8815b02b4142c21f041a2d62081c31f0546111c26586f3105903ce2f0888510a655ca056c20d043e2da437888b11206235c2f08605120a221430e87cf11fe21e408c8b61099653dc27e8493020603d42c7897d275219aca0580ad0276031cade80f30d8611ec3b3838b098e3edc7d5828505de3eba3d5c6030f55266e30281fd0f4926661118ace932f11246314995843e2d824c9c7e117e5262e4c584d69323502409d498f8d8a1b245f7498d96ea05945b7472f846a1cba4c5c6bd082526263778bf69253003c494492b889224aa478c44511e10b3e19482ce930f10c4aa1464b889a192a13ac06d04e925c6155830a821317540844591823a25c2114d2370556113ca10842d045100e62c88038914b181c452424d835e0932316c433046a1e7a23fc6c524e911f623f847d0c590abe15682af09ad261606b8aec93071bcc4be498182be341a4bec6c912f925fe11892208f57112437d81fd0f5525f618f871692f717843f04979967a1bc457f49778de234c226ac4d527e525be001896f28411cee222873a914f0da48d6473b88922bea395c72b0e75044608888a692eb180ca7b47f1885a1fc24b9c3e1053924a600982471251211e3cd86d3108d25c6001800912df1b04800496d8e7231324b5c0fb179d25a622981f2845308a416d49678dde2e1a4b2c6611d61258e319925492c31a649ec495f855a03124acc7df0a9d255e2c4851d249122e607b88b892ab3b6c17049478826251c395858692a307cc0e084c6808f011ca03494f855610b4a899270929718bca1d49498bae251a45cc0f919ed1a5e227842d26b615cc34b9253249e37f44654697889e0aac34b935b003622e2336c2e10cda0b6a4a3c5d51eb6104a45ad25f22e91f4e3e988b4928b11245fa42f38bf60bca4a1c9451286309a4a2c0f901f62fd24a1c0f719d124fe0f88e1303d901860308aad02ba2c3a49ec105160124de35c89318182135a496cd351a161cd46834929868e18ec13e461b8b8a186a493c599158d248e7698e89098d14ee39a853a92430f7c12280972b65243e0cf890e923f135c32086390ec124762cc8c289237177c2f08c32922716ac65541d9841a0762174c19f2a15076630c88c7036610b40ec92332619076630c81b3118e07641f0930c83b3088c30c88c70366244c56781d9157a2adc8f6901307fe100465d41d9959a2aec4588901108a1bc422486050842510455f8757283e0cdc1e08397072a060c12e82e903b2245e9c491189227186446381b3085a512c55f954111fe47dc9288913242e2b1c1ee8915a4621cc4a7c4913957a150455f490f833600aa486c7391213)))) (q (q (ReplayFast.packedGroup 6 0x34a40ff8d01078a1d5c62a848d030a24044828845100e08b416382fd05de0ae20c0c01d194200dc00e8d390316336468b841f085e48cc7a08d01030234a20c5c01d1942007468b8bbd006e34e42178f411a521d5c08141818546350c307941e8207084c62a4085806e00740c08d38803b08dc217823b003a48cc6328237003a10bc99c83bb0476512c919844f2aca06bc63c8c7f04e2107c3ab810311fe240441d8845010a2f5417a86131dea0a843ed8501193e2524398873902aa32642fd8f3c820712345ea408598fe11143ab827113b631e41ca839704ba019c5ea82f503160a841878311249e494c9248255010a436a00ec10318ca31cc081823704760d441ee94cb085e117c21b831f0de20a8c63f8bd50eae365c212861300390d46081823b046e10bca258c6518e60a8c17acbd518f231fc309835084e331e419b8c7e840b02ac08ac5b103e5040e11d8237085e0f840548f4108be0ffc21b8103090a04546568beb19823354309920b1202241493b88071b8e335c6698105040a060c6534115885e0f8422f83ff090a3d0408a8bfd19ca33ec3ab848d11fe24043fc92771b8e33f4138850919dd09c62f5842501ae08040aa85ab138104561f0845f086e3d04054831f0de20a8c2f18c1f084a0e4440f82710a1230da081c237085e08ec1f0845f086e3d0408c80d30152045417a831f19be2ff46728339083e0cdc30992090eae3bd447f917919fa20ec08181550a01045688c8339022a32dc1e08cc08673337c1e08ce485eb32dc6568beb1982184c4ba920a822b0a8c2f18115181d0af60698c73191a137c648423b867208dc11d81ff0a120d2c4d8423b847609de1a58b768477191c11b833923da10dc1ed823b057a2d9c5c58b990c26482c18f82a30de210943ab801d803a240c41582ff04ee0ae215ec2a5078a1d5c1de831f0de20ae648b911c854b081c60f423b846e1ff419c4133879e0cf49e286ad28f21a3417a4085854a047411d82b9057a02147fc81331f750ce6284833881ff0efc07f4419869e2e421dec20717f90ce64d88339196e0ef4660875704262faa1dec237067210bc7a08c64867326c41de834d0d92081c6208c1f116e17bc06b8338877b08dc4d8842f07533d041a5434f840e303a1a6c207186d0d2e1038bd486734724aae429385261ea211bc237035e142402543338896064c3ad93511c0d0c5e054921884e31094ac94237806e12bc5d1422f88660dec14f82950e7e1a446e18913253506062178f40822b307c4cb8dce81ff0f2c68240d38de23cb2031d4dd120500de4df803708aa014a01bc21d04160c9c20d843f006e3104926890710b231ac22c4037841610fc0318455009617f4193841b08a23104926890710b211641dd8419181e034c929924f0f7210cc0c09285006e4afa069c20b00c62d9c21f845500963104377924d1206235c48388590832303c47f927d086611543c287b904e23d9c4ce40638666106c3168119062e018c4d684330de204544698455009617f419387b9250a1b0438b4063887e106c22a811d25020ea40548115103e018c307929080c71bc4151832708361ef400e890310560bfc117806301a609dc68240d3864e0a8c378801d08360ef469080ff05da0ce41a5834f046e0d3406980850f890c5e193954f10aa47c418b8115a3e20c9c08a8e611a4118b61938b8b1732045442a886c86671944105845500962ff437882a30666303c4e8881f11a609c61e984330bfa0c9c22a87b9250a1b0436881410e2a397c31680a90d4208e4138433397fa106c4e8885506651f167e68fab0cf63e72328c4550df915d61ac888f13910c5e7308cf2855b0c5c15689668a57371c96c932a88ff02ac653430590761f14150830482d3422c0b287fa820707a42ba81f2809700b40818c2d0096040c69d8d3908521b142f68d910fd1040e025820b18aa315c2f6847f13a223b206dc45722f502ee1ef892102d2261a025c52b00963222048c0db0462243c04881f0809714ac011804b017630b44d58d1b088610d405487b90eae123447f89011076211493b86511a6e273c6848f1108420cdc4e483971a66060c2fd85a50f3e4c440f540bb8a5630b42958d3919d611244d78d2e809730b44108ceb0bde040c69c8cc70d9202a43dc804b1a361d5c24688ff10f2270a025c0030f0a11441ec82691dfa573414a8667132a4054a04804b0056096c95d80ba904330b46638d390d92184c0818425104114ae661802313a626fc21a843f0f72082c2f7841b1882132c730860f0dde534c47f80f50ff221e44258fc9018e1384100955d0a561b049768c4893a726fc1058beb064e1b24aab8c408bc7482c481882b0de20bfc12e829d0d42178a4e8d1f11cc2310217bc757134e0cdc17b8394939f0bac49049cb8de20c848a349c988423c624e3c42120aa1ce474049c5ab764b124e1d55d1a5d27061ef91ea8ca324e46e38650935709a477e897107b226aa4dfc20b18a926f68a1845722ed26ee048802a935b0f0c67249ab821e0434051802a860b10d41824921855624824bfc611020a1c723c9c85908330f2420c433387920cca042c7930109259e0b4816f00552486490897e91bf0c8463947a58b4a506a366c40107fe0f7c65d46519a66227c684410381ae331a011c023137626dc366875f0206259c46f86c50bda) (ReplayFast.packedGroup 6 0xf3e2cc8bd084d74f54135827c862b0dd49c741e5850216540f240dd8562043426980dd018909b69ea8ccf04d71a6c2c441fb8066090204fc29d053e09ac06c809f053a00ac488890b04da37f40fd85210e5d0ace227807e81a34a9c9fe409f813e0342058c2b3062901c603880b087531aa4355810686274a2c189830f24a6493c34a81fa869702b41a5836e8317546448288850c0216542f2861c815b007c070836f041a31440568c350bc207941ee923107fe181445888ff120a47dc44294f50c3a314c24293a0815b3144380821f16ca02b40729231080248845e940ad97d2062c2f280ad0c0a00920c5cc53088230fa056d3a10b3a1d144548b64803f03841b7801f041a062c26c83a90159062e1e784d9015a0f7421582f30316119c22f84370d9a18141df811b120a2214ab58bd08317136405682f30c0a062c5f6847917cd062e26c80ad05e60f7422486050bc210ac15780d7084a312c2cc897b184206840c584eb02aa1d444508200879f076420382230c0a1fcc55c401f841a03841b7801f079e14241ee8619187222c448288852b221814179891b1bba18721e7c1d9079e0bcc2f28223158a249c3d5440784462b321e7c99904462ae456684411589027604e89ba809713140f8401f81c20dbc9d4801f0c321ec4381940a803f0a0430c8407079e007c0c884010095101e10f8b68879f1124302831f11622414442821f16c2133cab586c11c862d8a1dfc6fb0de2310a1dec7ab15890e3e08280f7167d0cee2cc8be683cb087c5b240e186de4e0c11280e1041a30ba070c0e1041a30aa070c0e103ca08342c7836b123a05cc4e0938c83cb0834618860506d618646138441070649ec5f0814118521cc41ef81e481c30dac17980e1041a2472070c20d0c0a0382175c7330a2a1d4c19d872081c317941b582eb0c32309c379861d115622bc94388d702820f7c0548509005a260ca7b8be101ea04ec07085ab01210df610f8ba086df0a141068bf0850b0a141b7838f041a0f74215944b17e648c41ff842908de55045fc88ff02e647dcaa6837c87531864a22436f850a0dbc1c7439184462aea1b7c20d06de0e44a658bf2872317943f0418b867a06840c5438f841a08945fa436f980216542cc8bfb05e62fe21aec94315f905163f0814513350d46a7594f4869f0c7c468434d8c763a721a5c6010bca16540fe8d6c868f1cb41a34339a63e4e8a17ec6fb12ed0bde1c782fe855f0c7c15742f58c0a1872177c3c52a7d012e91386d90096515a15ec6030c390abe30286f10d924982152c75511650956300870882f31b8486a40ff8b4a25a2050c4472a29024e0cc8f208027004c00781ac806f028404a802a803b142407f8255003a1c0c1a58036803b095407f801d006e06bc1a58435048a0f6c472840701c205e419f809282f30f6c65d840123d9024e049817884e71a4c08340939c861d1447287a104620d0404988bf04e654da109c785002a1f5408783448207322446f8ca081ff00dc0d78419055e095415e801d006e03fc152834d066e11143ab81030426310492692c9120203d442295230ae50af601b834f055e007401b843501fe0ef4224815d08420a941a68207066e0be42f78c550fee20e46cb82011d6a0d72157c01d04aa00dc21a83a884e30abc2ee425599f200da116c5132806371a08ac19d033208c201bc509006d012e1b7807e806f007402589b7006e404ca808270806f007402589b7022a559491884370d9a00dc62a8d431a0223e469e4115803a10d402589b7289608b40708255022a0aac227923305ba096411bc62f249e246208ac0c7022a09c2101c44b135d045600e843528960f840549235086e046408a8c551a8634046948d170c261bec65a83c11202446442289b4822b034c08a87570f4e240448188450f9e080c61b8c41181e2ff430794f707820bda101c0d30eae1e9c48187cf12022114309823719de337c6798339066e53dc1018396846f184c06987570f4e240442282371a1a26bc6874115983e04549044255803a10d4a2586c105b2000c12a9233026a1a5a12ac25504e300dc650425587c202a414a829f0d224a6c25f807b03e108ee2fd89a2846f1d5c117c3c1136a0ae208ac8ff0ff2341468f842120aa17bc691820102aa0452116c01d086a012c4db944b284208b400e8435009626dc117946d05c20f84150801d086a012c4db944b006e31546948d170c26269a117c04b136e1e6c3ca822f18aa350c68088fb1a7908be069801d0d8210d4a25822f19de2ff46798ce519be184c22594d3134e03d4150813b05b602a4766422f81a6046400e843528961e141178237006f2f5401b82bc846f50841f080a9246a04ec20082db0b56091c8f581f1002e066c060817f0a2e17742ff857f0f7a0da4a93422f8892034c69287630f4e478c05589030276235c07a8713057a1de41f0917880970074a16804a845b0aac2279233129e0b6c075801312520d1c9298888801b1344006418b83d202a471e41858d72232a0c0c34302d65472042c20b181d00de63981051921007600e8ca1003a06146948181010a00dc69c95651a020f7405491ed07fe31543ab8485091a351c480890524ee201c6e38d4b045e02a42d58d43154e041431b4085803a2ef40428ca0830b00dc00e8d390ffa0602042c181003a00dc69c83db010a)) (q (ReplayFast.packedGroup 6 0x182cad3419786de337a056c349015905460a8834682af1e1442341438c1e1a12012c6190a1200b200fc20d055e050c01281570bca149400f8bdd17de2f8c5f28bed084253d44c784cb11da23cc47a88f7092a47c441e887b110a557415e81f9247249341f687670eda0d8a0a1c20d043210bc1578025003e06bc5ee85e517c62f94265860305ee2fb437782f31202240c48288450f9e13f41198bdf066e0f042428757088a0e54344819702862132179c8b7196a0bca17bc02517ca17942ca82bd115647c45f6863517c90bce5ef958d17b50abe012820d0a120bca119c42f1e822f0a012c20d0049088e0c18952837b04dc67040258432055c01281bd0c32181411983e104460acc1c8422384960a8c45886f108922404481927710560c7c17f85b1015e07c40c184850446068438085950eaa0d6c2b692030b721eaa119c0252619088e1118abe80e7256c0054025804a086430c8459004a18643d88219256606f45ec8541179100960de8219085e0abc0128bff0c0a0a8c4d38c211e822f5a012c2af02ae17ec10c842f003e08cc1f080a91e820bdc012858f00e607ca17bc0a9053e0a54348929b0036003c03d817c804b08642178f410bca0092039c1710cf601cc3d140258c0a00944c942af843210bc9198bd7043210bc91982338a122f341b38bce837b007c10c81bd0c321ec48098bc6837b06f4608823306de11241578509180d08ce217857282af055c119820d17cd08ce106823284ab48fc458423382ae007c5ee873906760594119825517dd08ce00f8bdd043210bca25890917bd055e0ab8233041a0bda1dec3bf131108ce10683bd02ae007c1118acf157a249c11943bd8446083410c842f0bbe055c4938ab724660ef455d42558b7a0fa2125c20d080d07f60fe9371058a3faa0fed0e909de44b20dec20d04462af2025c04b03e5055e10681fd037a055c10c824b04aa11fc1f083ce84ab060c0d084851835092e2cc815683fb08349d08156837b055c00f85990a41055e106821902ae18643d890132566007c0fe8425037a092a0abc20d0432055c12a83d7034211fa12ac01f0432179428a85751896306c3ab82548aeb10bc4868c210aea0af460c4575915647c44588bf324662f2228ac42f182215d428a8c028aeb18141eb9339004a0dba28ac7570a29092e626890d184507f66098c0b0496300a0abc57503fa007c2ce820d02ae180462387ff18a5055e2f092dd02ae31322cec20d181a180496e8c128aeb083410c842f03fa007c2ba859d18a21b0c5fd923317a5167610c859d18961b0c5fc923317a1167630085e102ad15d660886c306de15ce9198bc68a43083460541fd803e07f410c8521041a18642b9845917a115ce2b98509186915ce3008359111622b4ab54521841a304c6068c0b0c020e0a0fec20d03f9122e1e0867283fb148410c842f0bca512c0fe8c4b188e306c3ac825584aa30f20fec2190e7218140fe8909183907f639c842f06b2222c3aa81fd11c61e0c931848a8a43007c10685e5182230343aa851584aa3022280c1470359137e0d09218833309a41f8417d83e205f40f441818332060210cd383041a08645f08c2f0a123b7c09e836781ae0d9a269c6050c3a22ac8f886350279086610c80f1003e134430c8053027a10fc9268793120d0d7eaa0925906bd1346112820d1809133e0bf81f526dd12161e0833711e1115e364955c888325e437d86ef160d1066377871686fb0f64ad7415782ae422a142cd8d11d90956377899a846718141f44145a5d623b204fcce719c6051201cc337078215d200fc5e5003e00e404f87c28073142404f8281043e095400f822506fa2e6c5ce8b790b2a035c26587550c3a196401c88ad174e2e7c43c94bb1c85027e106801f0692027c0568233050a1eac09e430982e60812119c55726c104f61128c26813f1214284801f013e0f7c9c640f38fc2305204fc485003e04f404f801f1dbe186400f8053041a03c436487b9090a02ac90a81e3099e031c07941e3844a2472079d16501e644d422b89052a82305204fc01f090a027c09ec441271903c61128c2e813f16ac3b1801f041a121430c80530f7204f4078809f271a078c25f84d1053d03c6302858f0832187204fc0ab03d203c49c680ab0466027a078c0132812483c078409f886604ec08684bf053a0c2404f44d186ee1f8a267c6190f72035c80544af82de02940f94485803e4e0a1a5c5091321007e1a4801f069607fca054479a47e49420decbc908de2f4200fc20d003e1e2c30c81bd17ae11663d89012837b083400f8459069255940568601050a06f478688ec88b318643c587b120262f0a179c2231571007e10683dd003e0d24ab280ad05e6155c2c793a101564852179d4cb041a0bcc3f08c2085e70d24ab2828508b202b200fc2f3041a26641068407003e0f7430282f7090a0cd498681ff084a0bb414242f784462b1a00fc20d080e181400f87012aca0a143fe831f0546088c55f873b084a1d543d486f105da2404481927710560bdcaad401f8692155c00f81ff26190bce23c820d17de2f9c179860517da2fa4ab28595004a0a1223cc525041a0d2419d9565050a02b45f684598de223520f7c0a903dd11061ef833d04d23bf46d092ef005604344094419915622b48f891f70832558460b83a51869106661183a518a5) (q (ReplayFast.packedGroup 6 0x83c28783fd07ee24dc98581770136084425994cd26aa12840568517064a1f7c8fe409ba68a09a4228809b051a40141d881a50af618542ee87b3207617cc0a24211802a4d14107850f00460ff449b80ad0b4e185426389b30af217742f986250dca051658b8144841f143437e40ad8dce02b424741e5815e57320a2c061211902e62d694cc815b005401180ad01722c2c1088abc817302e410883c715862b3c2cb87370eaa11c205ccac11662079459240ad802a008c113820f174a30c46028c25028a3cd2020c971026a00544b88f55017210b421882d504d2010414a80ad07b208c2056c0252686012402683d9249e1ecc1a880ad125a1b9484643518b5a15449298748868b0054118c21d004502e67aa897104d20aac22880b9021e0d1411883430826493ca0b8606817302e44a08f5126863c9423b8247282e198414c434f8556450491542f7a37e456c8e240a1920a201c48187cf0c22041437d80a105ee14121a3c661282d0be600a850d1a750ab63c38789020d08fe06680cf18bd0766122843124420ab4a2340df87ea51aa04bc3e1246a404c1ff8401012e32ec3d84097815e510491a883320261ec411f81d9023a092c1628323080a100c1f080df1b623d442d581f303e20724024817f121e145c2fd80bd0bba0be42bf8775012d0be681681251f61037e91a840107c210b47ae80df121e329a04bc42d288248d44198401047e076408e824b058a0c8c17c8fbb1eba049404b93692069076608e824b058a0c8c0ec8763015e3eec092872685f3047412582c5064636c481a8125015e3eea11fd01307c251b49b186e883d308fc17c409787c2006c04b819f05d207a42d2817e858b005495a42c393be0b0c1628fe8810b00540428c2d19d6111c69b801d1a1200547648d3a86770054707408585fe0d3c042833b068e082c629434786764894476820b23e211aa19dc0150792105c21f87551266546447f890123ee1f3419d820b0a1a315a19dc7370f1a1c443c04085802a021417f834f0676082c606433b868e10fca8c88ff23ee53d4105833a869f0bfc286834f002a0d441058c4e86a3005421f8ec90416315a1a7c0151a2d0d1e1058c128677142c60342ff802a143400e42fd85fa302c39a8c1285fb1cdc4b642f99f72049481942f58552229c1b4916b0eea4742154c73111460da48d7877b22d90a063648c2484ab095464e873718ed095639a873918f508fe09881291f2508ce89881311f8508962498584842700545fe8213186d088e3778332843f1d5422591d8804b1eec01242138cb63102106c3c105f107962f6839c83c7005463f41d9802a349207dc6090de603ec1a7871d0e2e0c0438c82a90a061bb432786cf00d623341324025802a4adc596401f9a5e005600a80252751005600a81d9003d06560729270832310bc1558f411eb1062e6258e611879055e2d193111bf104f6567813d180103ce45c80f2827b03ec07b8c4482372d142958b20821b033c66240f3871e2c22078c3230652316a075c5c30b963a24276854c81c301bc0d240ad934205744c040258a12083400a80ad043e0a045b2860116d22d7c0708b6b03ca0092070c21f16be178421781e50fc22d6c7a0940a815b00541b5409fa3ee1fe4214881904021b04063946c81230efc1de8bfe804b17941a84015841a007c01280152aca48dc1dd8833085a468ca2086190f62055c5e3860517920cdc0488bd0802b007c0128015044a301404f8c31015a3054214846f1852458c5e540ad93562f2a04fc01f004a00541128c050bca18641098db9123a03ca00ac225002a30c4302809f070630a204fc225002a30c42a08c15244a23dc44287d1084206042d88025015617942848c25184e08cc9b081a103d605540b8820112fa0e4a00ac225004a179400a8c29123a1ce44848c2f05ea21fc1114015803e00941128435084202ac2f286190b6217ec3dc92850f3e1b043698731000611cc3028349002a30541e081910fca0d7c1f186a10472236a00ac2ab08a20054075810d021e114c0ca4091aad61f4c4e44025841a027c012836f0892181400f80ab0bca0efc08d8905110a1874ab5858f0b2a02b46068c0918162f1c1f082050a1205c40b58091180d027e1068605013e108400f8025288202ac2f2811901c211241df811b11fe240448189051076211446b8885027a1874ab5858f01e2062c1e08337090a26d40c1871903d61ddc717418b803e51040558c1b18322f241f082050a1205c40b58c1701230244973892a81e311243b18c1d0db603c209ec44918420f044da8bd707c24462078c9b5228903865f9819107c22f1204fc5950aae007c01294410bca062c2248445013d0096106802509a203842f28595044a134c6174025804a08946178bf5186209549124025844a251411286190f72181408c85e517ea0bf408d88ff1206241443c88d7110a18740f1936101563f3c00f8025086a17942fd92850f3e1b0436a86d30e7a041c24d80f1027a46a4389823f2a5108ee3aa88348447007c112820d004a305400a8825184d064624282230fc1055e1558191089e10b491995012aca51042fd823b0d821e5400180eb0d2e0544086810f02ae114c79e861685ef124c9e042f3883a54ba13bd40b04ed04ce2158132857b17a429d42af8c1619aa125c24b25fd08ce2f082bc8433) (ReplayFast.packedGroup 6 0x5ec0a2414d8b420c940a694fe82bf057c23f44f7848a0b7417d8e6511b910ee298843a897b1edc342811909ed11f628485c2855317c406b82a8873b1bbc3788c6e83730e740e881b921650e768af81bb214905260e08149273a4ef2175c55b0aba42e2154c6c50c8509c63429568845b08b4641424d881a09c2116cc8519162f2c1018c6c8433081c01141778436008a0b1c221001905660ac800d041230e20acc50d1c99046e0bb9518820300742f2400d959a04040068b528203046c080846d260e10bc0ac91a3160d056698385fb040e2accace858d164100362f8810108da0e74006411b820211b4983800d0bf61ebc3578b528203081c55985fb260e003430a80fd0b522d4c7489225164223b422683d70342386c8f881f1049a123207ec6150b5215aa006d30502022cbc00680fd11fe47dc2fd802f16a607941039251156624d45a2410182022c84597800d01fa240493b88ff23ee17ec0178b5303ca11b43b18dc7168a081c90b8ab307ba05cc2d782a903e612f42a8410183ca1ff459740fd83ca54c407e400d965e07940068101091a1d443ab8b2109d6068437541018bf6003430a873111fe47dc1038ab30b5215ac90b8b5281fb1ff4590400d8e6217ec236800d0f5e54f49878b52801b11b43aa87310896184c0f286ff16424e442e48b530e8a2d1408d8219112649dc44b888b12020bac3d686eb0b26144c0f286ff1642184c49d9595089e17ac583921d045a14dc18180fd02021be437a816302b211f400645c996424c3ca98458d86062cf2278c4f1160a0c843084569803a1ec21a9c7b106a513de8a384f10c22272c58244f1863e0c9c14643fb863e0e4a142c28510ad0f463889146866315ec48f85dc84eb0fb400e841684b317cc2b4424d8ea2010c04992ca82a7066c0b5815282ef2f0410c4135841214ea087c20907d1039e104839081c7082411340d9931e2f8c3638c3a8197267c61c4081929a13d42f184170d9217ea003c1f703ea076400186c10196001c27b802b00ee01b40408009284203644a684f5036503660ff942100061b042ed85c909e212d44164081881a07dc0fa81d90196001c27b802b00da01d400186c107f6500416e824502ee4ba40ec80cb000e13dc0fa81f70056500403b807900ea000c360840d07f60b742278311246e3d0414780030d8217442eb81b309ea1d7c92992490b1a123c3aa8f490e223b02003c0cb03b207d41fd897d021e02040038f410092038c6e992e90045032e09a83fb089e117c00186c103b210341fd833112de508416e82751cda036403a807701960db497486de8197508407380030d8210341fd82dd03ea175c1738ee51d1209640bb83d10c9a032c126898c8197000c6ff8e031c2e356438880ca866307dc08981d900061b04a0081b309ea00240018ae315a21b1c57242538d8e1c6c42b41d987f6113c22f81d9026b043c09a800683b30f8400186c103ea07dc20683fb01ea13dc015807903b20b74828800915a257641988da483b30f841eb83dd077607d40fb84bb07f6113c129892312de16ac2d981d908ca1a4c42846d5881600041bc46d38c0608c4168861883b3076400e8f4483b3145436981b303b219ca369d5650365076691386d9085a0aac73b80970a29045608a81d88da300743dd46cf871e0e4c193836a8d9b08841c746c3841e082c28146958a42082c2764693877e56940f1434f85aa1b141a74689802a10743e54071850e01c221dd41924de167a0f2c1e51821005600a843a8d0b00546b240d3802a034a081c0150205007600a801c804700540114673802a2322335c01512b9196600a8a928ca300547b14637802a27ba31ac015250118b600a92e48c3b00545b34619802a2e0230bc015163d184600a8cac8c0b00545fe4603802a2e2a300c0151a0517ee00a8b4e8bcb00546a745e3802a2cda2cfc0150b3d178600a8ce48bbf005468245c3802a347a2dec0151a3516e600a8d2a8b3b00545a14599802a31222cac0151769161600a8d228aff00546994575802a35222b9c01519ad15b600a8d368a9b005461b4541802a307a29dc015181d14ae00a8c2c8a43005462a4515802a2b2a282c0151745140e00a8d3a89df005469644ed802a34e2269c015196d134600a8d0c892b00545894485802a2e4223fc0151a2911de00a8d0888e7005468c4471802a2eda237c015173111ae00a8bbc888f00545df4417802a2bd2203c01519810fb600a8cda87d300545f543e3802a334a1e7c01519a90f1e00a8b76877f005463c43bd802a31ca1c9c01518c90e4600a8bd4871f00546444383802a328a1b7c01519190dae00a8ca086cf00545704363802a350a1afc0151a410d6e00a8c9086a300545a8434f802a33ba1a3c01519f90b5600a8d0085230054679428d802a33aa124c0151a5108c600a8bb0844f00546204211802a343a107c01518ad079600a8d170412143458a41a5812605fa056c06d11d1029e2d981f08137189c263404180823d541a782ab2442026c1a382df048e0a3c148845104d20fdc1d89005002a12fc8ad84df00461d2c4dc409b802a01047aa834f085a0aac910897104d20e140f28023041e026c16f8299282e19a426084b70956029c9a2930b02ee154458b8061210641ac84385971421026e4b88f5500820d3c21682ab244250840f28249048e))))) (q (q (q (ReplayFast.packedGroup 6 0x824172416382c6322a29bc221184d14861108c2889ff2bec57f8b0127ca2c22073c0e707ae02ac46340e38156018a012c0e30049105e04b922509a5039e073838f0156105a073c4ff01ce018a27fc01d070617c41ee83bf03c63a341c8441788aa1b3403142eb85d6105a014c593005106c62e181b08293051c0a4424d881e0932040c6c10101053630a814c821f043c10b411b887e046a276c2f9166111d62bd872881c70074071441387fa1b521cac60b09fd0c3e21188b482d3107c0b4413d855a11d2079c0f302790b5642888752b36123a149c20b1651084e1058b26841b082461741d9841230920abc6e300c5054629d85410f72025c1f4841f041a0544307822682a323b42a0853b07820cdc2228757283e1ea41508901108a0e5412e81570c3a489415088e111a6150429d83c10eae036c1078785003a1ee4031842f012e0fa41518605089e0c3c18881d90dce104c16a81510a9a084c3c083910d4202bc4b942138e621ce42cc85b11be9055e2a08757088a0f0419b87a9120221141ca825d072e20e40d784ed0526196406d820f0e7200742cc87b900c6055c2a6822704264b242278f0089db1d5c3c5873708461ed414985b709da1e3a28ac4290be2081c2a0853b24ce13b610688ec84a309442ae855b213d0bae17590b10ace46ba273c5090a0e018a24ad09b04a2157c894446b855610b42278412882f42b48c6855f233d0fde4c585dc81f3131c28381c081ef03dc4b58bc481ef03dc07c8c6e87cf185429b435b8dde0d6a15ec6ef15b900a601482bd0e6a17a41f3888d2a1903662738de281970364065421da68a08741f9c20715810ed63b182f4870f18a425b943486d707cc4dc80228297052c0a7816583d605921b3c367039e06ec7d14367a16606dc7e04363852a20bc1da42c5803a0b12148c2910c010b463aa846c858b06cc071c063118e043c1ee82c505a2038a10fc60d043d0b1671982c48527111414943519ea23d7a03fc3d700fd0d1e28b93f68603115410b42ed8602474c17691e686030c043b5877723890c068ea876d23610bb63b891c285ab1b243df42c7819e033466441659366008a0afcfd51fa215747eb415d82ba12140b2859482bb05740af40b189ae1ae405842918522180c15cc2070c090a4611e922511da47c414885e1089a0f5ca2583f70c0a1abc24682c7068d0a468828290847b0a341058604831f0adc3638329101d043e08e810f0366025e0c78063012e039a117c227196a18120c7c01d0f6208bc031842d07e600748d1846707ba063c0cb86050bc23a44300418f88ce0f7400e842d07e608f40c785b8847b119c1ee801d20260e0c80985f105a60efa0c7c5df031e0d7a117d01301cd08363ab844507820cdc8f88841041a21243d383950c0a0a84ad14063918e06cc1808351085e018c11e923306cd018e28a88c706020d440d982d501b60d8c335848d12022114309842f0c2e110c17386f106ce0f8422f83ff0802018c20b8cbb045e1252031c6f105ce1094151831f05da018c1c382b886c7404c1b34301885217c416a86170366231c28a8e8d2a62125447f842b07ba47dc928878f122a167216ac1b3118e14541eb844d0ffa117c24a83f7085e0d4422683d7244a23b435791f108da1234163c1a10ac9018e22480630f590ace2d481ea8493007c105822683cb082410741018186104a06dc5690202003406d821682f318dc0bc40db81b60f841b541018202036c23582490a421a541ee8e9103c9092e284863681b71a5406d82b305a9036e06d8521020a0d8a06dc2e70d0a0b1c12582e70232007418084ed0f6e036a180c01d2b210b1e2e4852105ce11ac124920912062414415880706020b1c08c838922311726173868488d711ac34a807f889a01fa235c5c90bae11ac10e84ec8baf0f641b545c987ae15a623582070a4101661ea846700b23d02189c4cb09c1061615895bf018a0c3c92792530309034606883128a370f84492430b8c665222161c34d27490276286809d05860c2a04ec51b061602743a8839306d610a42f886c70f22206c1c8451b8ad23be21d9c3bf07960f1a185c01d07060f54134809d0ea23d049e583f903060c2c07a933b041d0276286809c8763081c107409d813a0f5c1ea827685871e2c7a2409d813a4ce41fc918701ea11441fb83b3085e0ec4161851a8b6b081c223451b830631641638807120a54f46a681a111dd0b0e286809d26720fe422883f70766461c07a82c30a36060c91288ed10020b1c1c843b18586027499c83f9230e03d422883f70766060c21792370a360ec42da8803058d16d65e7839117860aa42858bcc876332541868bd88587027499c83f9230e03d422883f70766060c21787fd03ca0b0c609830d1a210b0e3fe809d0a362f1c3fe81e5013a4ce41fc918701ea11441fb83b3030648dc1618cb3061b47cc90342c38ffa079404e933907f2461c07a845107ee215c476880123e216d206ec2c31c3d0276228933907ee0ec41d98269061a172406e850b013a09da05bc2070a75027605b8093013a04ea2e4c50d0b9117462e885d718d2323a2ebc6c70d8a317a2e8c15918ce1b2c65245c988a24ce41fb83b104d210b4217838307260dbc1b582a906b5170e0e181b720c106c67cf81b11f4d0436066810c8b1b0b2c02891fc8a6f217c31441458dca) (ReplayFast.packedGroup 6 0xde13284ab05fe434402b8095003a142409b8139004606ec0e3908f20c6051c0709299006e0e8c2e6895f02f1015e13280570a1d062625590cf00d6130c86984b7219a194c33e82ff21a21a9c9cf88bb20c61c1497a93a3092e0e140c48557037e423a034c1c720c5015e26c84c321a612dc86684ab219e015c14390c900fa0bfc86886530ee2436c035867d092e21ac4399283103a1204a0c93a30eee1494831838521b20dc4784405789b2130c86984ab219e19f40d4885d25ea015c14c849700d201ac847839f21910a6617f90d10ab6157426290da80af12ac86782ff21a2015c2ab855d25e6423a02bc0630dc6130c86984ab219e19f425b90cd05fe4344428849700ae155483185a30c5906a626190d3096e433432982ff21a21204a0c85250a5e418c86c8371106101f617f90d10b2e01f486982990efa432c0d4835504cb02bc07341a98aae0bfc03e90d121a61dc486d877d21960a642cb859304ca165401184890bf206a4847855d0956433a0d4c06f074606a495c81c480fb01f4261848680fb0bfc868851900fa109c847855d219e12c42304427884e130c7d4451985fe43442cb8354890f0a6417f90d10b2e164c2ab84870b2a008c24485f900fa1a34299908f0a32432c3bd939b21b114ce14c82ff21a215742c54519a5820e8c28c854a80fb0bfc868855721b64fb42ad908f00fa433a243c29908c316647d442999f520bfc86885970b26155c86987710eee1df486d90d92196504c864829900ba09940118b7508c21224866426585fe43442dd908f0aba433c34c90d30aae1ddc86e877d21b214cc86592ad2826435c1c283d3219219e40d5806721aa0994327870b090d16ee86982ff21a216ec34c90cf00623ea405780e70bc116ee2ab90d305fe43443bb877d21b24b0486545998062162e25490ce884f00c424f90ce859312d486640318592433417f90d10062162c86c40318592433421382ff0062166404193af03e1109e17f90210063166416490cd00be124c04181af05fe12d486985df0cfa16ec07c90630062022c3eb870525ea109c9ca84968b770b242dd90cc884f0e141d684268bbf0bfc86890d30bbe17863be90ca8bbf0bfc86885df0aba423c2ab940d0b31177e0d7805f059243342cc859d0b77436417f90d10b171ddc2c5459d85fe434433784830a4a167c44c92f5092e19f42c544838e46120c41f45998592433417f90d121b61dc42c5c4b521a50b2624981af05fe4344164850d0b16436c2ad93bb10de1dd486e889d219621442cf85890a62075c831458b85fe124c041847b098e1a3401a805f035e434431e8e550a161aac1b2808b21b21f5c3ee872325ea2274083858b079a125c2cf90c90d02149486b892f0e9a1aec21983a726d9162e17f90d10aae15743b2908f07b20eb4978450b85fe124c041847b098e1a3486893cf0d5a436429793a710c6227428542c9806a017c0d793eb0591142e2cf877b0aae157486588c5098b0e8c8474483858a1d32164c2ff21a24e9c86c8493010611ec263803500be06bc04587d725ea4eec86d82c921ba136497b84830cae14949d590d48593143c34686630d5a0074497916305910bfe25f90d30982129c2598fa9219e433402f8653006a0bfc0d785b3294e1f6494192f709b2143c169801d012e05e217fc4bf21a613047d484b3219a129c867805f08c200d433e82ff01121f643eb928325ea437435884970c4e1da2230c0350ca6529c01187d909b2510a17fc4c105fe3ea2213d3a321910bfe0958125038606dc7f382ff20490d56283802285ff418c262908e85a700743dd90dc859b11e4a8c427b84f642d40db8fc484f7073c0dd8fa4831f1b947c1418b831e2f9c0c58c29059a313413d8c4a859b062c614818f17ce2f442168f411836312c2c58b6307c248cc91a8bf907fe17c46cb82d311fe302c429809e831f0bfc563818f059a313462585bb18790b360c58c290b3213d436087af085e0bfc563818f063a2f442308c4b0a16306a0c7c18b185216645fc844f031e5664626418f98961b1c17f8ac70652109c3c5818b18522fe42278bd10be2215c066821b11ea23dc5b188230fa248c41f082cd0402302c17e8355031d162e17f821b158d09ee17f8ac70b3213d43d7827b0d8254046198bf9019e2302285ce5b18790bfe28685988317115414982ff08aa0a4c6258c4d0b32142c619858b11da47c40c54521803a083a1cac0630a0e0e5217bc61505ed0e560318b27164a132c560844b0c2a11b42ff87550bde00343779519072a23fc4818b2910961f3c27e85590b5a0bde31082f684e71c8c1394333866e0cca1c3c259096e172ca1341e78be61ebc1c341e185fa082458b40e78bbe02ac073852107ae079c0f083bb0bc22f2419b84450b3a1ebc07e85f7070e2f4c01c8bd08b3b2f647548ec917a2167424745e18bbe039c29080ab07ba0f5c0f381e10bc21ebc01785f709ea141c1c395bb2b0e4a7c6679501022e04441048ad28bc317841048ae48bc33a441048ad68bbf148405583dd178e082456a45db8e6247f412a45d788023bc406f45c98c3653ea2e1c0cf184907d60fb81f5097516de30a9377095632e22cec5f3096e570a2b2c2e50ac915a625585888a4302ac2908565956e08845e5452181560b92149c52105262b1a290c2090a41076611081d885cb)) (q (ReplayFast.packedGroup 6 0x57404a86510aea161423f85f1078a549204ac21b040e018c29081610a8101f62f88737078254940aa85a280f3165439a85f1090a0574aa2405986aa012e02c846f00fa111c03c861904620a14025405980b20f1a03ec0790c3208c42388023058a17f400e842f090a018c02583290da61d543779239248e23fc48186a111ae0f1c38b86c10f461cc403e83d5033101f641d841f08de111419b82bf2add01e61188471004601e422382c50bfa1b64242804b0dde216c47f842100fa11bc222833707820c1203ec023088e012c377885b1206235c3e7882b003a018c16283850322180c224832301f501e6118847100f201f4237809d0c0611243fe8ec9090901f6011842901ca1e2c21683a511fe47dc40c86c1032a0b8406f860305421bec1218353090901e6031878b0ce501de066803680eb2aac1048b6080970d5406d403785460c7c3e0401b8436018a00bc4c11cd5003e00780170abe159c8214017854e407a007d047209e15748114009801e005c0978129026204e40048f751fae039c2618fd91fa5002608e810f026204a40078009002e04e400d81f31aaa0f7428380ef0d2e04640488f908037043c283801701ce07d408e800f01de130c025400f821e002409c8cb1002e047408b926926164aa4968844f2462566403a80e708ce117c0f683fd035a185426184b70c4a1774ae1857b0dca0bd2004c11d001e006c00b8009022e044c22780bf006d002608e8139021e003c00d92d10012005c03a80e708ce04fc021811726164aa42278e3302fe117c1fe85f309561884a2a85dd0ec6214429f836905d501d6087811d0a0e045c97c844f2b3248c44a786e100db174427d401b825e04a4098810f0272047400d806d1aaa3dd40e98f8d0092141c0778f5100960f740bf80d90ee23e52036c01b021e005c0978129027204740fa80e7027e119c3d7850709561894310804b01de1b8403e815f134a0b52025c10f08ce1ebc0948139023a414c7fe80d91bbd006e261810f002e003c0978129026204e408e8f7503a6012425485071f1203bc7a888dd1ad250cc8c38f951f221dd43b6855b1f0e3e4c2a283dd01fa3b12007c12f025204c4087811d001e006c00c84bb1eea141c4a0400f802e04bc098810f02720474036807500f207c41ee932d001e02547bb8f7b0aba51541c688351f09003e03b800f20a225042168117111203a434f4017815e054c0d4810f07c221a4233812f026204e40f881f3052a012c03a804f028e000404a8f79002e06b43108625018217742bd87751f09054e0d48153021e0f8423387af10d204bc0988139023a0a2c03b81f103e6012c6e681471aa620cc0ff81ad032e06d40c741a982a6043c1f08869025e04a40988139023a06a4109828b03e207cc6ab807b028e01246e681ad106607fc0cb817e842704e40878131025204bc1f08153035221a408e80af23d6029c14a804f028e141c25480ef128209140d6817f01b20c92106c20d0eea1db481f420da0ba1dec82041a9815e3dd20a9c3e10352054a048c209012106fe4b182f483530f8409c810f037e0a0c0f8807b03e6051c0d6804f041a20cc122935f035205fa106c3e1027206fc14181f100f607cc027867b05ea258c9af81ff04b506fe1f08aa2836b082417e41a9864a4a240a9c0af053903663b180fd0c2a17cc28b80d90c0e141c9fb40d98ec6145c44385f301fa18542ee81a907fe100422d81530356036427280de835710b49fb946d05ba02f44a0863e83531d8c30a80fd12c610b4918845f207647f42c681d702d653fc24e872a832f05c42f9844f0c2a0ba428b85dd08a64b5c0608184831347f49f789a882f34c2c0bf41398b66043e06d8329021d041e3aa885081e30884106404d809a517a074c2b1055603a2070c2090a6d0256098812f1ef901f60788c75063a319a034c291032d016e64586ef190900de11b94331c9100c602d80371f520bfc86881cf0061016e01b8fa905fe434402d805d00be423c86490cf00d2432c96790d30ee20252034c0371f520174864805f219e1a7402d908f05fe43443bd877521b24b4c86d403180d2434c16480371f5200d417f90d10062436c3b690d90eea432c03490d300fa00dc7d484a9219e0c6c1e690c8806301a486984b5006e3ea408390cf0062008c03490d300fa0bfc86890cd006a0d9428585070116436435584830fba1494070410780d2434c346807d006e3ea417f90d10c7a395425290cd006a0d9404590d90fba198c391889d020e167c2928531125e120c3a690630bee10cc1b8939b27b216042bb83630d7a0e9a070c89d0b3d01a617f90d10eee43643b890db0efa432c07092c3211e437403e80371f52128486680350ca601a4a5390630fb20dc494181ab0d624bdc86a852509b2233c3728fe70f2e04dc00e806305aa049424e92d1204904de024850d1ea205fa070c2ff21a21dc486d877721b21a8403e80371f52433c263803106aa167204ac49f21b501a60da843a80af084c562403785fe434426190d30bc2099401b85070a1a008c0349063008601c4864818900d2418c26190d305fe434402b87770ee2437486c90db26da0dc486b81ab0e164352034c265006e141c01182ff038e434202bc265006e141c01182ff21a201a425590cf05320e1401b850d04ca130c869867d008601c4864806b27fd) (q (ReplayFast.packedGroup 6 0xfbc23b4143804a0254ac84131804a142403140e5929650ba05bc5f1040e02dca56854081a7009434780628177489491f822e80ef04d403b841d004a018c04a80db0f6e02ec25e81190262034c07283210c0a17c43f486c10e220d3ca2b8271048a0a3c31a917a817704d403b841d032a050c05d820b1102089a05dc07701b60c9c0a180250dfa04d40318149044e0e441f480bb1bce14ea0a4c20b00ed050e0a4807681cb009404a87b7028501de37e8135004a018c2de801f0a5610a42f880770ada064c181828d01b61bbc1428039061a1fa402984ef01ea1b0415580e502763f2406f81bc80ef04d42f88429003e16f437e91051bce23fc23b91f7257a1e3c2bf87310b4a145c0b993e900ed06ae01280950dc218dc8bb41518bda0bcc06d4135804a0254107813500c501de012809500c601dc290813584160be203bc02d032a036ca7a88ed23e20cec1059207003d009610d802504121872012c21700fe1b8c012834904120542012c3010436047409a8077004a141203bd34d026a025c10481b30356036c03b83e883670f747198604835704d416281e4834b35ec0e88d6e802f075400b404f852a0a7402795a882af165c428400f82be04a400741118a3e1762053c11102ae06243d985ab0342029c2b480af19da4f2a0c4c3d70f65055e3d881118b56044428692b303420c5c0a1c1030263046409841118b5606840ab811107ae16dc05341118232055c08b85ab0a0e06842db85c903e2137c1d08111045a2b4c10a8bc481e303c400640c99b120cbc20087b30d7e08d2049c00d008f009c01c8429102a23b48f886c50bde018c0238441089e2b14a9e848d2a62081c23687511636008c30a83d7012616a40d08e1b03e2010c96540478fd22b1201cc429102a23b494391f10bde132c90386ef0c1e1c7c91c8143196a53dc42784fd0192158403287ea804f2b0c30981891676069458c90ef11fe47dc90b92510e622cd401c8b0d004e2c945618063040e008c1ee81730b5e011c2a841a580722c3401387fd1649062601c8b0d004e2c9403187af03121bfc58c418980722c340138b2500c61ebc44f8b3515861d5c246890124ee371c23680fd043100e6561803904162c9201cc0390046081c56140399586018c01c846d0d5e2cecace8b19066e0f045998223001900e60318039166a2b0c07e8b3b1d2206ac58c403980c600e458c959d1676108c1eb92bd11e6223447691f1089a14941a48ac306b211b42d481a11c3607c424680430ea2069201ccac300724b1c59d403980c603f401c846c81432734037c06f08da062457c80a1085e565c031418980de11b40c48af3157206cc575844b0c2617a40dc88ed23e21ea43a881bf09d6081c0d08aa0837f018c5798ab903662bac22586130bd206e447691f10f521d440508207154216a40d083d7012624fa0dcd2670ffa2ba20d9c4792a610626037846d1572018c0c48aeb16da06ae2d081a107ae515425581f08313184c87788ff23ee0284912820715d248c455040a180c618542018405086e113c2268ae715722bac309875703121ebc3d48af911fe47dc9288af30be6168428b85dd0992028457841899572184c2278ae700c618544438af30312163c2b5850715f22bbc21493150019062655c844f15ce003490588ff23ee06249288af883132ae42278ae7241624043e6844d15d6018c01780fd0e620bbc550406f91862bb40d58ae900de2bcc289859303661bfc0c48aeb089e2b9c55c8dc724ee24046cb800c8367018c3d78af9059a112c55c418983562ba437f959515d60abc550406f91862bb40d58ae9157254f447f91f716da018c1ee85af02e607b40f981e700de2be490b8731093206220d5c1ab15f21abc55c41ab83562a84031959d15d6122c55c41ab8796165c0d5821f157106ae03187310e6e00bc57c40d79676035c57c41a995ae2b547488ae483330874011419787d2035c2a64195889610fc29541498416150205cc0810dc2002a023c42b00c602e402385ad032a0cfc0a48378832b16cc215932706f20dfc1ff83410cde118c3d78746808f02e40ca80470382014424886650ffa06fa023c37f008e0daa0cac0b90ffa10ac0ca81c102e636541bd84090816018c011853d0be612dc31084a1032e069c2c1833100324a620cbc06328aa1d8c168827a832b12dc1b540b9832a533403180b90be6000421581970c2a145c2b5824d096e0dac0a488690356151a0cbc195246e018c05c94cd0ffa04642208197034e12dc90a419783724814011419580c602e4a6687fd09f207fc8b181190882008c0ca81a7037106560318081017218542b584b50dc2046422091c722e21df48d9419181f60fda0c7c42b07b647b412293f1031a503a0b0ce610dde49120afc25109290576019808882a7413c3b7904c8197020410480ca827f081c1f441398066128ca4841318d0a451a097d5ad22cd044e2d484de821f46cc8b890eb1f8e468418391d682032f841408c2e81f704042ee40e98ba201ca06cc3c32179030672e93c8817f036c31b86e109e2450a00ec01d0a0653d4476928712fe007a04ac01d00c501e60d780790a4206ca03cc78b035e1bf428a87b10e060e4200dc09500f2007400d409582ba036c2378595090a108419b873907820d8441c91f1116e08c203cc09508de01e42234095816e) (ReplayFast.packedGroup 6 0x152c0a3811105c60b0c4288081008a3caa030c7850fea36f458b8e2480a7008c2e385d500a61fd402a854f00c1015670a81cf1ab5014e0118001081e10442e785c70f0a17541a8817b27ee0b8c4a68f2b039e360a025c1551b7a0182020c7850dca095411d8f6a806f0b4405c40318062005431385b3098216b4283802302f6364c0e18e2a8063005431385b30b4e13042d6850d0a0e008c0cc86ff0ec600c46c7821b05a100c63c2848f0eaa070c0db8e2701823942016c4a90b99009605692d0803f073c160401d8a0e005600e8025002a007c04a8f44802b00b40188015017614ea00ac01d002a1ff41038078803f007c0128063003a027400a820707d2036c0128095041e15041428226803f007c15c8014803f00940318509003d00c61038014805b005401280950761007e00a8025012a0ec406d801f002a00dc1038196803f04fc00ac0db004a025400a84470c3a00b400f8485244a23b48f89207046100b600a86fc803f00541e383db028500560128095003a511400e802500c6025c04a801f013a113c00a83ed07d24a8c20384d30852105c39b8443066e0f04476952510923aa4400884102aa0a841e789390ae64a842d2851b01a6060cad58de8802b0054012809508e6036c10882a90262134200ac01d003e0094031809d01b6025400a85b906be0aa423e4015803a005406d802500c60cdc1e0802d0be21b1c39b830f047200c405483e1053d00c67488390805b00740168015004a018c04a838301da56c2016c025012a0e0c00e809709b608e40128095041e110c1e0806301520f8401680310aea01042848015004a025431b86e122cd010600a80db004a025403187110a1216c4370812f03e2131c24f800a80630f0419b84250e72271c15d87ec805b0f0419b801501b600947d8911522221a9401a808d0fb24a0c358816925ed007e00e8025012a007c22c80970726009404a80690546009404a83bf03c64bec1c1401f80fe0076012813501b604c401680390491005600f8015003a0a240a1401d804a02543d880150d2250bca50801f0fe20054348942f004a025400e914309ce18da00ec0150d22007400f94a1258a50bc01880db07f60104099842b234609e2020c025012a018c1f2809d00d100c60128d951b3e0ecc27381aa803f1bf400ec0150d22036c01280630082528400e809d04d21ab4a17801f12ca515c063802d04921c7c09a401f804a018c36880950d9e092c8a1401d8082012ca6580152942007c00e8031004a025405394cb07ae007404b81af251604c431b86e1222e3ed4893805f027244fc37283d7004a018ca658097012a14240c0820502e216c431b86e102fa44b488b827f0eea002a00ec025012a01a4031809701b6007418f83e9082e23b49438509142625fc1f1404b804a025402080a7002a036c031804b0512014c27884bf062e04540424053802a012c144802500c61b44a50801f035e0b4c7de911f006602343ec9283255e52448a58053224612e489a80550eea453202ac6ab00820054012809500c60eb449781ef2075014e01280950cbe4bdc05a84d9056e02fa025c02500c61b4400a94a10d2250bc0818055228501060c9802500c601dc04b80150f921a4480988d9069609f200ac4c30029007e01280e2803711348f7944a802b005400f804100a6025c13b8015003e0104029809707aa0f6c00d80ed077602dc04b804b08de008c03e848481db009404a814880a7014c3508025012a04ec076814102930e0c012809502ba083a0a0c25301b503b607683928277036c1fd831f01db0f843234053804a02541de83db00d1007606d8025012a09d418f8600802b010400f83bb01b60054278813502821bf402985f1047a0f641ef86c70d120a8c2de92fb08ed005601280950d86007c02083bb01b60054360881911da47c400e828d241614aa00ec5f101b61a24190823c802b0eec0128063002a515c1478140802b036c00e8015005a08f41908150803b036c0128063051a14ac00e84ee8083007c0128063012a04ec0a4828f01da515c4068041085a01da076c025012a03b43618025012a03b41078149003e05761f085b481db052400f80ed032604fc30c901307b201da076c01f02920a3c355813b01b61b1c0c990f11f96441c173803300ba009404a815d0fb21f5c957870501da098c8d2862b0d0e12942568241001646248dc83492076073c1b291de82930e4401280950706052490488ff23ee206401280950706036c03186c50a120dba0c9c025012a1ec209dc025012a1b0409d838307220524a2c920882930d6c06d413b8cc2009404a813b24ca1b7435b95a1032904ee012809502763d1403b413b91fa3d5200fc02500c6007c0a482950002050c0c981b305b20b5c123813b00ee25f41a184f28367009404a88271c161adc0cac7c700ed064e0a18077070a007ca1b8025012a1edc2548cf90d0a442c7e791a9067202320a4c1430281015601280950706036c03186c50d8e0dbca2b8392803f04c401280952b2205243508025012a18dc03186d1220e450c7e589bd19f213b42778b050bda558447a887b11ae007c06d80252a5200d402a87128293036c0128063012a050c368802d02920e3c1c186c5137905260a19537005a009403186d101b6025403b8135008217b43628069220e450c19082f10a56)))) (q (q (ReplayFast.packedGroup 6 0xce0d7855700f2039c25b81d500ce068405580170efa41fc05990ff0cfe032404790e500f21dcc3bc9195232e464c33893ab26da20fc8c880950065032601e865310224abc43288bd28221a9c29a8773232646548cb93ab26da463c3859190816701e40ea81af0aae039c25b80670efa4a740ad4067a29e45448a9843b20ed00fe03c84c30956039c0f6803f0456019c8a8817522a5019e0b4817d231900fe03c84c30956039c86f84b700f202cc09e862f026212ac2c4801701ce00fc06491510eee45649d5915527b243f433f90a30c9a0e143a7924f0e0a455c45d8066827b01e425580150976042c2ea81310b12039c0f6801d098607d400b826d19da0ac41d3813d0cea1e7437088050f6504f61ba943e819301e4255813d01921df487f40c980f204c425580150976042c2ea858901ce07b425b81f5002e09b467683ab056205a406483a6827b193403c81310956162425b801704ba19fc09e877d070a42ac3a7924f02d21c148c893ab1176463c033c70b0d4d00fe32680790956005407381ed096e130c00b918522a642b40b1910100ce0e2401f8aa504be1a0c1739049233500fe01f8817255e09041a4817e82c712ac07384c322a601e48c68131002a12ec08585d50b1207b425b81f5002e09b467683ab05620e9c3bd919d01930c54a1f40b380f212ac00a84bb021614742ea8589096e130c0fa801701ce05dc0649185231a454c856865f007e058c880826d19da0eac15880b302fb1dec8ce416380ce0e240b18aa504be1a0c17381192335058e40b92af048252441a4874d2339032603c81310956162425b801701ce02ac0be80c9027a45443bb9159275620fc9b69155012a455c3858162827b042c28e858924921df48c8813d19021de438591932756463a09ec5c12155032603c81310956005425d810b0a3a17542e985c50b12021c25b81f5002e039c1c2875d027a0ad40c08169275602cc3a680c908a204620c0c655229e454485190fd007e1d3c3bb881722b24abc296417d80f212ac00a84bb021614742ea8589096e07d400b80e704da33b41d582b1016605a40ba915082d31df40b4417780f212ac26180e721bd005e04380790a2e005c07e41758eee45620b4c7792325057621a80ba82a7174411f8ff482a3572426a414d841a054c81c403b807607dc914414980f21e54370896f0277021c09d41438cd220fa0a0c51701f904fe0d48ab6827701a41a34139929602bca1741378b020bd209ac20b159d02de05b8961015904461ab83b4802b044400a411382260052099c2b3002904c62db8014825f0bdc00a4123870e005208ad4550029042e2ec8014820704dc00a40fda84e005207cc0f9002903b61f3801481c7053400a40db81fa0052069c25900290306a7d80148137026c00a40bf8ad6005205dc56f002902de1cd8014816b0c9400a40ad85960052054d1fd002900be0178014813b514400a4097ab32005204ac4f5002902264438014810f185400a40858c3e005203fc5af002901f62d6801480f316a400a40778b4e0052034c5f30029018e2d9801480c31ebc00a405d8c52005202dc625002901563108014808317dc00a403b8bea0052018c1db0029007e2868014800300542e785d50b8e00c4314850d0a0e00043c4840f0f0e1e1400f81af0f6600ec26183a9096a09bc254804103e207cc0a3805502660684742804504c201cc0bf804905c6174202ac5cf0baa35a42c18851021608ec79b82971e3e3c0c2c9805f0c8901062e785d509521e1c3c483a90f0a1ecc2e3818907ba35a40228583008100ee00a87850b9e171c31487b30a1a141c01d80550106131c02d818907c2012c00481250256376c0268da680b725441b9808680ab005401d87850b9e171c31487b30a1a141c02a805b096e018479380611daa1e1c2e784050f0a102c2ea877b0eea3d1c7a588e700b90186202878508160dcc0ee889100bb01741d781a103aa104c161405d8f0a377c4b18dbd02e640ea02dc9511af6048c6bf40558f0a062413283e11ad6014e004804b801a011c572403b802a173c2e386290f0a12ac250803b0312012c0ba8d7b1afe1dc46c7403b83e2127c0ee8f2700763b52025c0150f0a1ecc0d785cf0baa06241ee83e102ea4f5402585570b0e075c3fa85db1c4a3bfc799843b1e8d012e11d80411e063d2c14b8e9b1d86149402e93d6808b3a143a0403380b60b941108ab6803f00c400f80150b9e171c6fb8628803f00542e785d50b8e00c4314801f096e011428380230a1a00043c2840b006639f402983811b7a0d5c025862304362532029c3710a963752019c3db0f65007e00a80450baa173c2e380310c52141c011850d00021e2420787870f0a014c02a801f1af606940dd83711abe362c0198d7f075212d41379433259e1ecc2a595a10aa635ac16d857080671ddc6bd401f802a00c42838023008a014c02a8349003e073c0e680331da20dc4799865d00c23c9c120880b10224abc38283b7117a018c74382670ed63cda031c05d0cfe072c04486a706463aba030c0150baa143428380010f12103c3c385c70f0a0ea425a826f0a963cac2a982db0ba1014e0e181c71af5011600a80450a0e05da025cf2b038e3872022c0150b9e10442ea85c7006218a428685070002103c3c287b300a612ac25b804b00c20d440bd8ea127ee) (q (ReplayFast.packedGroup 6 0x7c40cd81a1003a00040438761000a190426b801102fe07fc0164005819600142ee805b08cd00f621e84408067063c9bd946c802f03bc37085d1009608fc80690070efa3ffa00ac04d01b6005405381a1002d0056026805300f20054075803c802b013402980db015200cc2498079013e07b400a804300ce05fa04fc0db009a02a402984671bbe016c434807901560004043819f033615ec2ee803d09764aa405e809e815300cc2498079010e01a403f85170f4a04540ea8958813f3ff40908ffa80a70f84073404d813e036c02983dd016e0f5c00480a9009a3ee4372900f094202d2026c0db00a60f7405b83d7001202a400e8591023a000409584a101861b940f4804d1fed030e04380690a2e0224071845d08b60642054c731003a164402983d707ba02dc06d80c308ba116c0da800100f2021c054816b0a8e075ca128946818702240da40b7816e027e02980db07ae0f841ee809e816f01e400f80c300a60f5c062813301b6131c1ee80b729c605a40f440c580a601e426383d707ba030c05b801f01b60782061c05307ae0f8403c84c707ba036c2ab81d70b02050404f80090dca06bc061825520e208cc21d9120818744e489d876d2255027e00f813e80a70074061807900a601fc0f980f9098e53349f8809f1b29030e03c801f00a6126c0f885810342067c0f980db05ea0ddc061804b04122f645e78bd710e22f32029c05300f207c40f980db0dca051c0bf8051026e131a029c01d00a5030e0ff929b0535027e03c81f303e2067c4b3842b03420004061801d013d030e0fb8087098e15e42c0805b05ea077c07d405380f207c40d081f3013e131c2c082f503be15e40cf801f0002036c043806902e602240a4817101fe0d340fb81510bba24c405e805301f610b406195b5030a3762061c08900f207c40cf80ff0342027c263858105ea0004043806903ee15e4029801f029205442ee893120a6030c06d8de901ee012a029c07903e2067c07f80870002027c263857900d207dc2ee80c3017a022400f858105ea05240f981730342036c1fa93b322260b841f88052813f01e40f881a103e6007c00080db010e070402882f5121e15ec04f81f700d205cc09d854702a224c405e89631ffa3fec0908131035203142279508818b48d43f7409f80a2258c24840679c6600b61ee801f0232119c3fe802d02460314033800902c500b600f812307ba007c08b87fd023200b4004912f223240c4092877d1f6e130c89b402d803e027c3a8802c813f0f7400f800d246210dc1ff811708ce01843fe8119085601fc0838ddf18e20dec0aa8239013e40f482b877b2095027e233806101e61e9c47f84ff0be21c9404f806e820f48c41ff83dd003e119c03087fd023210ac03f91bd22f21df43bd91cd23c64f149c0801d007a244c94d86ad10c202e2062c3dd003e045c3fe8467023201fc42887630246019c00482d1237a41642c9893d0315019e3b1912f22321dd48a2402d82460f74233810702b6130c1ee846700b6021c0ad842b24620ffc9e284050802045c03088690ffa01fc0f981f102de243c01680c50bba147400e874701de0dec0a6818f1b02019c079895b0eae1b1468e80270e6a07a20adc15b02320f748b487752355056e08c83dd02461dcc3b8915e82470244220407f80fe05cc8b1801d02f205f41ee8309242a12bc09184b7098601540ad814102ee060491b94410ec61d5408c8189073a324a0c4d1cd22f21df48de418187ba10ac12b86d682fb007c8b1856482f3059413281ec82c7018400e816282cf086c0b3417790ea02fc247403780c200da075c0092225035e16880ea819b035c06680d7019e3342000c3fd000105d616f81fd014105b611f8ada82d34be40bc416381262cfa0adc06902da0712064cec5258a0f74064413da37e04f42cb809d00463b141ee9214827b164c076c093168d03ae2208b1723c502cea17894b2b7600ba007d501085a1194200813d12aa50dc330844d08ce0f9413c801f000e0adc25f8d69285e12d4254863b129603b405f802f0b961d3407e80eb03ae003c22082d108da41648c591bd21e602cc8a28707234d003e004800f0ded04f62168465089a119ca80801f000e0f7401184bf286635a426184a901da069c1b38441001e1512003c13d02b610b400f844f000e0aac729816302d250c477241698556113c71994311149058e003801f089e056c1558e530d161aac156846b261648dc9298e2282b710b409e801f24e20aac97c82db0452158c47e8888827b007c08b413181262b3a085c06303d903c608580f123b61c3c8a1410ba39603c6078870b07a103c68e7870d2279000e001886907c2174206ec3f50bad035610e80d4819348549c040b3a12a1574881409980ae1bbc078408f86560c8455d403d810e01e4055801d017e02bc0254017815e12dc00b826503ea029404c8033092601e40438131002a042c0f6805b0976174c2ea82b1007a09ac32584ce807b01e413281ed096e005c052803d00f200cc249844f015638b44ab810a80af038402b4033815e00ca033c649001900fe15b86e101de037201ec451034613340bf4033814a12dc03c8557035e12ac261803f03aa00cc8c2918d210214c401e859f11364a0ca08865f0cae439c8cc8d8103f2400a019c1af0aae01e407384b703aa019c019877d2305) (ReplayFast.packedGroup 6 0x424483084dd0a4a0ddc0818fe480373e9c25f81cf216d006600f8fa7003a129c2508019216e42a48638021008201a40b281cf00363f94095802709ba42fc04687d925064e9c0a190c48043129c010808700b9008600c90c70d32129c85b8777274a431200dc01f003a129c00c90b7218e1ddc862877d12823d44853928f06e202249bd4019895242ec2538771216d005e2b3855b216d00560498b228027004c377816680271bbc03a400f8d66003a008c65503f5003e33482728013010402e4007800621d49588056800b000c00f80af0ac9000e0318005000602ac029846700c22144003800f0ffa0022007c005000602ac003805308ce0b443b1800f001a01842208119237a45e408b905902c603cc91c877b261d003e00180ab000e014c719800508ce214403080ab001302bc55b8ae50d5e2b52003c01d000e001400180ab00a6119c4288f5101de10b4a25876300121b5c0af84b12225001e00180a5000e000c0558053015e003c03f84c3002205b421680dd08bd0046007807f000602bc00180ab00a6119c0308ffb0fce20a416f8016801f000c057800500a6003c00980150ec6002400840158006014c23380610ffa1b947fd882f28f2006a009c005000602ac029846710a20184009842d28da512c09c811080270334163842900520b3c0aa81830215003e00180af000a02ac029830b001e0024008816d085a15f433640119ff23fcc3ba8ff0801f000c0298467015e0184a2587fd085a1b94a3186e1098619d2003c4b70007007400f8003000e25cc002800f0ec6005405f804b001208ec104801121f241cc89d8fbb22662f5c5e68bd9260604941f54007801e0064002800707c247ac00981f080330f740334007802a0014945801f02ee003c00e8763017e006402d80070026057c004813e802701ec2804007802a02fc0078007000a07cc0f5801300f620240d6862f069a053c20a40198006005405f80d30dca0bb200ac005003e015400a83dd07c20eec007876304760064004914c803300342368ab715ae2b5415e8332802b0154233400f87ae119c02a800707ae07cc3fe805103e2051c0bf85490a7a01a40ce802b289610b426d83fd10d2007c475844d0076151c9fb80ef255212840c281190032020400a40078006131c002928b000e0f5c9e5849f0035001e00184c7000a4a2c4b9800700c2007c3b1800f089e0344155801d01de1b840198036801f001c0028003098e4a2c4b98061003e08ec0078009003a012a007c7630232007c0919144800f0014001801f098e119c1f083d7003a0e34003844f0232048c11d91e4800f001423383d7071a025c23283f9085a034407786e1023203c400682a502b200240678ff880070014001801f0b9602fc247800707c20f5c1c680c9003a12d40a5800f0a461544017804a801f18cc71c4007803a07c4002800303e6042400f85cb017e123c003842d246e512c3b1802f004200340a6804701e5001e0f88005000607cc084801f0b9602fc3708007010200c40394007801e000c00f800501de07cc2e580bf091e00b43338a8f000e1d8c017402d8dc20a54036400f8006172c05f801f01de5284018800f0dc2032c27d40038062000c22683d711d6007c0f8819d2896119c434801b07fa10b4a50801d01de016c02a85dd001e006495481850161006608b81190059003e37080ef00de02e40ba8775007d000e0188005001e000c1f086ab003e07cc0f8886910a2051c00e86a9055a00bc01b81ad00b6015400c89410bba1ad4a36402f80121d54008cfbb025604947fc903500924d0a001c01d0062003c02d8031001e00443568639005e48c431d806100aa032400f8001008a000a017c0050806101422d81f303e2051c0d6805b00aa0074a3740118062003c03080c90c6219943338661003e000402d8055003a152c008845b27e200ba008c54b2462000e00185dd12620042001c96f0005003e233801f07ba0f8425a801d001e198c3338661013a00bc232804d07f208dc13c402f805e50cc002844f073200f2007c46707c250cc00e84b5000a007c3569479009a113c091800f049e03bc04a848f006604f2026c46707c250cc00e84b5000a007c1ee809708ca032407283f9085a0274188803d81de035c019c00902a500c600287630d1a00141eb944b03e607c421683ad000e0c2c356402d812219da00ac03d021d001e3fe804e800b005406d8079000a01a403f8517095212d402280310e4602b2002c01f002a130c00283dd07c200b400e80b3138a036c12a8011000e4d0c2e88032805b005400283e107ba2714261801d01b64be4008c25503d2012a002c0150986007406d807903e6001406480e500221a34016804900e651b4065402d802a01e4008868d01b6007400280e509860324074801500f2130c0f981f1033600b2008c015098601e40f981f103360044026802da46e00b40bf404d802a0014356863300f2130c0f881a101b6007407280c90ec203a2008c015000a01e426180db003a039406481f3095e012400880cb04aa00ce0b6901080230394a36400580f2005426181f1033606840cf81f3003a036c00286e1031e48dc0bf8dcd0145001603c8015098607c40cd81f3003a036c01980150d56007403c84c303e2036c00284750a3a1d1c0658072800b036c00a8079095200c435484c303e6))) (q (ReplayFast.packedGroup 6 0x24140808313005610d4155847b05c20084008402980061b040138018802f002c00e800f000600345ae801b0bde00046178c27000a2f2c01292390c1e0104057811311fe240c0608c1510f21f3c1c58313002e002423d8493248e1a8404d4003801e000c011c01d0045009e20c85392ab9007e37784cb0c1247c4943884f2472158400b4007803e001a012c01f013100062e180008043007c012401b83b2000200cc0e10001005600f88748027196c000401183920002007c21b00010036104800080170884000400982520002002cc27186230bc6128871000300040028061000600c400f8001003a024a002c011003e007400080030046001405f80090ffa00541e2800b001a166c8b291c307b61cd4572400d8022007c0008005017e034c00e80ec8017004400f801d0002001405f800301a600243fe80150eae008c013800d031a377c00591c50d8a00a2002c001000a113404b8001000a1ff4004c011003e034c0048000800b01dc0078001803e0074002800107e6008a000c01f000200140318755003a009c2f7860b001a2c9c26586ef247223fc4808903120a21e442587cd0f9e00ac2888513002e2ca42498013006611ec0164013803e00043aa8005003a1cc43bf87830d422b641dd80af0041000600f801110ea006c0028b270c1e0034377801d004e132c0008063249a4b2447f890310f21f3c46b80171582124c0328203005e06842f780390032212c27684030a2201042c185dd066202f400982b7006a1b0406f4035803e003437780050e261064351832d106e21ca009c01f003a009c00285ef001a2bb400984568033004400f802f0342001400d800d003a009c59392c901ea183c377924d12061f3c00b8493003223fc43c84cb0002018c2f78039109613b428880410b06017492e8037006600d423d80ad165100de008925d008200743cc93d90d360c64274840d032100d600f800d0dde018c01985290a4e46ea019c01f000a0074013800d007213b42f784cb2a521384360815d002500be00f80050036003400e8027164e493403185ef003e0044307800d0dde007401384cb11fe240c42587cf0a22089400b40298b362d1a004c00302890016019801f0052082c00e80270bde106c004845500360014006802f01420aac55b926b157a015c01c8e6125922b3c47f80f5086a20ec43c897124560b6c55f86c104720cdc991955c805f007c006801d004e55645624029803e082c004845507760f0c01b803b156e0cf41dc8183034211b408d807f0525002600f8009003a009c0068135041600e45624009803e106c22a801b001a0074013820b1576023c37880572ab255540b08e610c1e028436086a1120600bc21a85650f9e2afc05d80af002e0f642498020800b082c00f80c700c60074013800d000a2af420d85ef158a132c730860f11fe1fe443c884b04024154270851102aa062c23d80fc800b007c22a800507be1592002c01f08aa00744a080351ea200140c18abf078610e4013807f0526179c07780c700c61d5c0048ab7066a0bec1cb86c11086211443c890109c616fcaa54009803e004422a801d156e1e84014818d2772002201ac01f00fe11541e98293000a060c0d080348077007c55f4037803e0f2455e4035823611b2019c01d068900c600f8acf040e2ad2007c01f05a2003a015c87d005500be22280d8800b018c002402d80d2152a014c43109ed008603189508037112c00f843f1581004e00f810d130a009a008c01f00420044006801b0006004c0144011810e006c10d80108053021c00d80110eaa165c042812e8043007c043801b0e86004200dc01f00360084043806310ea17fc02b80990eaa216c48189050f9e00a4097802b003a3092015c5ef0996005c2ac884c8053007c00d808710ea026442d89030f9e24143aa805700c617fc110801d004e17bc00b812f003e156400e884d0996009a002c00503e10086104801f04160e5200dc01f01a9003e007801f0022006c10d81868037007c3a1400f803e000c0d38763213e004400e80212172006c00687110e1e003c00590c100c234fa00dc01f0006069c3b18011213e007400d8fa5098242d40ab800e8037007c00d4021898612fc13d401b824e04b481188671fc5006600f8ac1003e04141ae4017899613f2008c00300b1003e00e801920c2005c7d3800f2176004485b84b721521df485382650046506442e92f5095642bc33e85970ee2125c863806b112a425a00cc0171f4e001401180430032424425590af096e42a400890b7001e42ec00f877d0b36429c0389097214201ac9eb4019801e42ec00b8fa7002242dc00c90c508d21df48534019801e42ec0088777216d005e008808302ca003c85d80830032004426390b703821ddc862401180c6008c2608fa7039a429c25390af00be12cc8548035036201f400790bb003e05ec2a9834906da3f94848812b26360042007c4c31f4e12d48548035095242bc02f84bf216e003c8618681002e1aa400d8021011643143eb92f52776125c86385572749005e7d384bf216e073c25490af097e007c0118003004243149e790c70b12005c43a4021895242bc02f84b5215212fc1b290b6801f42847d3801b096a42a401a84a9215e017c25f90b706ca022c86287d90fae4a0c95792f52776431c00790bf0cae150c08f92f72822) (q (ReplayFast.packedGroup 2 0x1400e801b0032004c0008755002a1d5c3a88c1517ea06841be8bca800b003c0114001803a00340018017002a002c3058c2f184a00040048c27004a220a000c00d0006002c002800f000600340058c2f16ba018c0008c250bde00a400b80150c16309c5e58025000e004c00f9239004e02bc3508bf510ee) (ReplayFast.packedGroup 0 0x58003001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37915 : (runProg 6 (evenMask 217) (s37915,get4 s37915 0) p37915).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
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
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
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
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h60 h63 h64 h78 h79 h80 h88 h100 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37915 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3460,Z6989,(R u1 Z3 1)⟩,⟨(R u14 (R Z696 u13 13) 14),Z4346,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1490 93),(R Z5233 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2383 45),Z6184,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z139,Z3682,Z7259,Z139⟩,⟨Z1017,(R Z4644 u103 103),Z1017,Z1017⟩,⟨(R Z1733 u36 36),(R (R Z5359 u20 20) u120 120),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2587 49),Z6414,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z317,Z3883,Z7599,Z317⟩,⟨Z1171,Z4819,Z1171,Z1171⟩,⟨(R Z2001 u40 40),(R Z5577 u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2835 u120 120) u127 127),Z6562,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4200 u79 79),(R Z7732 u64 64),(R Z511 u78 78)⟩,⟨Z1358,Z4961,Z1358,Z1358⟩,⟨Z2235,Z6010,Z2235,Z2235⟩,⟨(R (R u60 Z3074 60) u64 64),Z6727,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3528,Z7061,(R u65 Z28 65)⟩,⟨(R u16 (R u14 Z791 14) 16),(R Z4408 u120 120),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5254 u79 79) u120 120),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u104 Z2469 104),Z6220,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R u100 Z180 100),Z3735,(R (R Z7342 u64 64) u88 88),(R u100 Z180 100)⟩,⟨Z1042,Z4736,Z1042,Z1042⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5408 u20 20) u120 120),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2628,(R Z6450 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u16 Z355 16),Z4000,(R Z7649 u88 88),(R u16 Z355 16)⟩,⟨Z1210,(R Z4845 u120 120),Z1210,Z1210⟩,⟨(R u109 Z2128 109),(R Z5682 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2916 u61 61),(R Z6598 u64 64),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z548,(R Z4227 u79 79),Z7787,Z548⟩,⟨Z1395,Z5006,Z1395,Z1395⟩,⟨Z2269,Z6050,Z2269,Z2269⟩,⟨Z3208,Z6772,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,Z7126,(R u65 Z62 65)⟩,⟨(R Z907 u20 20),Z4490,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1564 29),(R (R Z5287 u79 79) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),Z6268,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3799,Z7393,(R u65 Z233 65)⟩,⟨Z1107,(R Z4773 u79 79),Z1107,Z1107⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5449,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2734,(R Z6486 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z420 1),(R Z4036 u120 120),(R Z7680 u88 88),(R u1 Z420 1)⟩,⟨(R u93 Z1287 93),Z4883,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2176,(R (R Z5824 u103 103) u120 120),Z2176,Z2176⟩,⟨Z2989,Z6658,Z2989,Z2989⟩⟩,⟨⟨Z575,(R Z4260 u20 20),Z7830,Z575⟩,⟨(R u60 Z1417 60),(R Z5052 u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6088,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3319,Z6865,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3635,(R Z7187 u64 64),(R u1 Z99 1)⟩,⟨(R Z958 u20 20),(R Z4592 u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1654 u88 88),(R (R Z5319 u20 20) u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2549 113),Z6374,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z285,Z3858,Z7517,Z285⟩,⟨(R Z1145 u88 88),(R Z4794 u20 20),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1946 u40 40),(R Z5524 u103 103),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2784 u120 120),Z6524,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z475,Z4094,Z7715,Z475⟩,⟨Z1330,(R (R Z4929 u79 79) u103 103),Z1330,Z1330⟩,⟨Z2203,Z5974,Z2203,Z2203⟩,⟨(R (R Z3047 u124 124) u127 127),Z6692,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z605,(R (R Z4298 u20 20) u120 120),(R Z7848 u64 64),Z605⟩,⟨Z1456,(R Z5211 u79 79),Z1456,Z1456⟩,⟨(R u45 Z2331 45),Z6132,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3359,Z6914,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3471,Z7019,(R u1 Z11 1)⟩,⟨(R u16 (R u14 Z779 14) 16),(R Z4356 u120 120),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨(R u93 Z1494 93),(R (R Z5239 u79 79) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2393 45),Z6192,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3707,Z7284,(R (R Z164 u20 20) u36 36)⟩,⟨Z1024,Z4666,Z1024,Z1024⟩,⟨(R u100 Z1749 100),(R Z5368 u20 20),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2591 49),Z6426,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z322,Z3974,Z7628,Z322⟩,⟨Z1191,Z4824,Z1191,Z1191⟩,⟨(R u104 (R u100 Z2069 100) 104),Z5603,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6574,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z522,(R Z4207 u79 79),(R Z7762 u64 64),Z522⟩,⟨Z1368,Z4973,Z1368,Z1368⟩,⟨Z2239,Z6018,Z2239,Z2239⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6739,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3538,Z7103,(R u65 Z32 65)⟩,⟨(R u16 Z797 16),(R Z4438 u103 103),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5261 u79 79),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R Z2484 u80 80),(R Z6230 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z184,Z3756,(R Z7361 u64 64),Z184⟩,⟨(R u29 Z1057 29),Z4742,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5419,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u100 Z2664 100),(R Z6458 u88 88),(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨(R u16 Z361 16),Z4007,(R Z7658 u88 88),(R u16 Z361 16)⟩,⟨Z1217,Z4852,Z1217,Z1217⟩,⟨Z2144,(R Z5698 u120 120),Z2144,Z2144⟩,⟨(R u113 Z2933 113),Z6634,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z562,(R Z4234 u79 79),(R Z7793 u64 64),Z562⟩,⟨Z1402,Z5023,Z1402,Z1402⟩,⟨Z2275,Z6058,Z2275,Z2275⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6794 u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,Z7152,(R u65 Z66 65)⟩,⟨Z922,(R Z4498 u120 120),Z922,Z922⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5293 u79 79),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2519 113),Z6278,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3813,(R Z7489 u88 88),(R u14 Z256 14)⟩,⟨Z1116,(R Z4778 u79 79),Z1116,Z1116⟩,⟨Z1871,Z5474,Z1871,Z1871⟩,⟨Z2750,Z6494,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z440 65),(R Z4054 u79 79),(R Z7685 u88 88),(R u65 Z440 65)⟩,⟨Z1307,Z4889,Z1307,Z1307⟩,⟨Z2182,Z5845,Z2182,Z2182⟩,⟨(R Z2994 u124 124),Z6666,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z579,(R Z4266 u20 20),Z7835,Z579⟩,⟨(R u60 Z1426 60),(R (R Z5196 u20 20) u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2317 109),Z6096,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3328,Z6876,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3642,(R Z7214 u64 64),(R u1 Z103 1)⟩,⟨Z967,(R Z4608 u120 120),Z967,Z967⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5325 u20 20),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),Z6384,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3866,Z7547,(R Z294 u78 78)⟩,⟨Z1149,Z4800,Z1149,Z1149⟩,⟨(R u104 Z1962 104),(R Z5534 u103 103),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2791,Z6534,Z2791,Z2791⟩⟩,⟨⟨Z488,Z4100,Z7719,Z488⟩,⟨Z1343,(R (R Z4933 u79 79) u120 120),Z1343,Z1343⟩,⟨Z2210,(R Z5982 u88 88),Z2210,Z2210⟩,⟨(R Z3051 u127 127),(R Z6700 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z612 u80 80),Z4314,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1469 29),(R Z5216 u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2335 45),Z6146,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3382,Z6948,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,Z7028,(R u65 Z20 65)⟩,⟨(R u16 Z783 16),Z4376,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1498 93),(R (R Z5243 u79 79) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2397 45),Z6200,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z172,Z3716,(R Z7319 u64 64),Z172⟩,⟨Z1031,(R Z4695 u120 120),Z1031,Z1031⟩,⟨Z1763,(R (R Z5392 u20 20) u103 103),Z1763,Z1763⟩,⟨(R u113 Z2605 113),Z6434,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z347 u79 79),(R Z3984 u79 79),(R Z7633 u88 88),(R Z347 u79 79)⟩,⟨(R Z1196 u88 88),Z4832,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2083,(R Z5630 u103 103),Z2083,Z2083⟩,⟨Z2853,Z6582,Z2853,Z2853⟩⟩,⟨⟨Z529,(R Z4212 u79 79),Z7778,Z529⟩,⟨Z1375,Z4986,Z1375,Z1375⟩,⟨Z2243,(R Z6026 u64 64),Z2243,Z2243⟩,⟨(R (R Z3182 u61 61) u64 64),Z6744,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3546,(R Z7114 u88 88),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4448,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),(R Z5266 u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),Z6244,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z188,Z3762,Z7377,Z188⟩,⟨(R u93 Z1082 93),Z4746,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1854 100),Z5434,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2705 u61 61),(R Z6470 u88 88),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u16 Z370 16),(R Z4019 u103 103),(R Z7670 u88 88),(R u16 Z370 16)⟩,⟨(R Z1226 u20 20),Z4857,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2151,(R (R Z5728 u103 103) u120 120),Z2151,Z2151⟩,⟨Z2946,Z6642,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4239 u79 79) u120 120),(R Z7822 u64 64),(R u16 Z566 16)⟩,⟨Z1408,(R Z5031 u103 103),Z1408,Z1408⟩,⟨(R u100 Z2283 100),Z6066,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z6818 u88 88),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3596,Z7160,(R u65 Z70 65)⟩,⟨Z926,(R Z4523 u103 103),Z926,Z926⟩,⟨(R u93 Z1590 93),(R (R Z5299 u79 79) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),Z6288,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z263,Z3823,(R Z7505 u88 88),Z263⟩,⟨Z1121,(R Z4784 u20 20),Z1121,Z1121⟩,⟨Z1894,Z5479,Z1894,Z1894⟩,⟨Z2768,Z6508,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z452 65),Z4062,Z7698,(R u65 Z452 65)⟩,⟨Z1315,Z4896,Z1315,Z1315⟩,⟨Z2186,Z5954,Z2186,Z2186⟩,⟨Z2999,Z6674,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z584 16),(R Z4280 u20 20),Z7840,(R u16 Z584 16)⟩,⟨Z1441,(R (R Z5201 u20 20) u79 79),Z1441,Z1441⟩,⟨(R u109 Z2321 109),Z6108,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3337,Z6885,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,(R Z7235 u88 88),(R u65 Z117 65)⟩,⟨Z971,(R Z4626 u103 103),Z971,Z971⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5333 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2557 113),Z6396,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3875,(R Z7560 u64 64),(R Z298 u78 78)⟩,⟨Z1155,(R Z4805 u103 103),Z1155,Z1155⟩,⟨Z1975,(R Z5560 u103 103),Z1975,Z1975⟩,⟨(R u63 Z2796 63),Z6546,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z500,(R Z4108 u120 120),Z7723,Z500⟩,⟨Z1349,(R Z4941 u20 20),Z1349,Z1349⟩,⟨Z2223,Z5990,Z2223,Z2223⟩,⟨(R u60 Z3060 60),(R Z6710 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z616 u80 80),Z4322,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1477 29),(R Z5222 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6156,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3417,(R Z6971 u88 88),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3501,(R Z7033 u64 64),(R u65 Z24 65)⟩,⟨(R u16 Z787 16),Z4394,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1502 29),(R (R Z5250 u79 79) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,Z6212,Z2435,Z2435⟩⟩,⟨⟨(R u100 Z176 100),Z3725,(R Z7332 u88 88),(R u100 Z176 100)⟩,⟨(R Z1038 u88 88),(R Z4714 u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1791,(R Z5398 u20 20),Z1791,Z1791⟩,⟨(R u113 Z2615 113),Z6442,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3992,(R Z7639 u88 88),(R (R Z351 u79 79) u103 103)⟩,⟨Z1200,Z4840,Z1200,Z1200⟩,⟨(R u109 Z2115 109),Z5645,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2865 u40 40) u64 64),Z6590,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z541,(R (R Z4222 u79 79) u103 103),Z7782,Z541⟩,⟨Z1384,Z4997,Z1384,Z1384⟩,⟨(R u60 Z2254 60),Z6036,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3197,Z6753,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3563,Z7121,(R u1 Z42 1)⟩,⟨Z883,Z4462,Z883,Z883⟩,⟨(R u29 Z1554 29),(R (R Z5281 u79 79) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),Z6254,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3773,Z7386,(R u65 Z221 65)⟩,⟨Z1096,(R Z4769 u79 79),Z1096,Z1096⟩,⟨(R u100 Z1858 100),(R Z5439 u120 120),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2719 113),(R Z6478 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u104 Z392 104),Z4032,(R Z7675 u88 88),(R u104 Z392 104)⟩,⟨(R u29 Z1260 29),(R Z4872 u120 120),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2158,(R Z5743 u120 120),Z2158,Z2158⟩,⟨(R u60 Z2962 60),(R Z6650 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4248 u79 79),(R Z7826 u64 64),(R u16 Z571 16)⟩,⟨Z1412,(R Z5043 u120 120),Z1412,Z1412⟩,⟨(R u45 Z2298 45),Z6078,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z6826 u88 88),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,Z7168,(R u1 Z89 1)⟩,⟨Z933,(R Z4538 u120 120),Z933,Z933⟩,⟨(R Z1628 u64 64),(R (R Z5308 u79 79) u120 120),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2529 49),Z6358,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z270,Z3830,(R Z7509 u88 88),Z270⟩,⟨Z1140,(R Z4788 u20 20),Z1140,Z1140⟩,⟨Z1924,(R Z5499 u120 120),Z1924,Z1924⟩,⟨Z2780,Z6516,Z2780,Z2780⟩⟩,⟨⟨(R u14 Z466 14),Z4074,Z7702,(R u14 Z466 14)⟩,⟨Z1323,(R Z4923 u79 79),Z1323,Z1323⟩,⟨Z2191,Z5962,Z2191,Z2191⟩,⟨(R u60 Z3009 60),Z6682,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z595,(R Z4292 u20 20),Z7844,Z595⟩,⟨Z1447,(R (R Z5206 u20 20) u79 79),Z1447,Z1447⟩,⟨(R u109 Z2325 109),(R Z6122 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3352,Z6895,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3672,Z7241,(R u65 Z127 65)⟩,⟨Z984,(R (R Z4634 u103 103) u120 120),Z984,Z984⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5347 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2576 49),(R Z6404 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z309,Z3879,(R Z7576 u88 88),Z309⟩,⟨Z1161,Z4811,Z1161,Z1161⟩,⟨Z1995,Z5566,Z1995,Z1995⟩,⟨(R u63 Z2805 63),Z6554,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4194 u79 79),Z7728,(R Z507 u78 78)⟩,⟨Z1354,Z4955,Z1354,Z1354⟩,⟨Z2230,Z6002,Z2230,Z2230⟩,⟨(R u60 Z3067 60),Z6720,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4336,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u93 Z1486 93),(R Z5228 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2360 109),Z6170,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3452,(R Z6980 u88 88),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3462,Z7003,(R u1 Z4 1)⟩,⟨(R u16 Z729 16),Z4350,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1491 93),(R Z5235 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2384 45),(R Z6186 u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z141,Z3684,Z7262,Z141⟩,⟨Z1018,Z4651,Z1018,Z1018⟩,⟨(R Z1734 u36 36),(R Z5364 u20 20),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2588 49),Z6416,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z319,Z3884,Z7603,Z319⟩,⟨Z1172,Z4820,Z1172,Z1172⟩,⟨(R Z2002 u40 40),Z5579,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6564,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z512,(R Z4202 u79 79),Z7734,Z512⟩,⟨Z1359,(R Z4962 u120 120),Z1359,Z1359⟩,⟨Z2236,Z6012,Z2236,Z2236⟩,⟨(R (R u60 Z3075 60) u64 64),Z6728,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3531,Z7066,(R u65 Z29 65)⟩,⟨(R u16 (R u14 Z792 14) 16),Z4414,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u29 Z1507 29),(R Z5256 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u104 Z2472 104),Z6222,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z181,Z3737,Z7344,Z181⟩,⟨(R u29 Z1044 29),Z4738,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u100 Z1846 100),(R Z5410 u20 20),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u60 Z2633 60),(R Z6452 u88 88),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z356,Z4002,(R (R Z7651 u64 64) u88 88),Z356⟩,⟨Z1211,Z4847,Z1211,Z1211⟩,⟨Z2133,Z5688,Z2133,Z2133⟩,⟨(R u113 Z2921 113),(R Z6600 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z559 u79 79),(R Z4228 u79 79),Z7789,(R Z559 u79 79)⟩,⟨Z1396,Z5007,Z1396,Z1396⟩,⟨(R u100 Z2270 100),Z6052,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3209,Z6775,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3574,Z7138,(R u65 Z63 65)⟩,⟨Z908,Z4492,Z908,Z908⟩,⟨(R u29 Z1565 29),(R (R (R Z5288 u79 79) u103 103) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2516 113),Z6270,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3800,(R Z7394 u64 64),(R u65 Z239 65)⟩,⟨Z1108,(R Z4775 u79 79),Z1108,Z1108⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5450 u120 120),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2746,(R Z6488 u88 88),Z2746,Z2746⟩⟩,⟨⟨(R u1 Z421 1),Z4042,(R (R Z7681 u64 64) u88 88),(R u1 Z421 1)⟩,⟨(R u93 Z1292 93),Z4884,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2177,(R (R Z5828 u103 103) u120 120),Z2177,Z2177⟩,⟨Z2990,Z6660,Z2990,Z2990⟩⟩,⟨⟨(R u16 Z576 16),(R Z4262 u20 20),(R Z7831 u64 64),(R u16 Z576 16)⟩,⟨(R u60 Z1420 60),(R (R Z5193 u20 20) u79 79),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2313 109),Z6090,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3320,Z6866,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3637,(R Z7203 u88 88),(R u1 Z100 1)⟩,⟨(R Z959 u20 20),Z4604,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1655 u80 80),(R Z5321 u20 20),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2550 113),Z6376,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z286,Z3859,Z7520,Z286⟩,⟨Z1146,(R (R Z4795 u20 20) u120 120),Z1146,Z1146⟩,⟨(R Z1948 u40 40),Z5526,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2785,Z6528,Z2785,Z2785⟩⟩,⟨⟨(R u14 Z477 14),Z4096,Z7716,(R u14 Z477 14)⟩,⟨Z1332,(R Z4930 u79 79),Z1332,Z1332⟩,⟨Z2204,Z5976,Z2204,Z2204⟩,⟨(R (R Z3048 u124 124) u127 127),Z6694,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z606,(R (R Z4300 u20 20) u120 120),Z7849,Z606⟩,⟨(R Z1461 u124 124),(R Z5213 u79 79),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2332 45),Z6134,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3363,Z6930,Z3363,Z3363⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3488,(R Z7021 u64 64),(R u1 Z12 1)⟩,⟨(R u16 (R u14 Z780 14) 16),Z4362,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u93 Z1495 93),(R Z5240 u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6194,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3708,Z7285,(R (R Z165 u20 20) u36 36)⟩,⟨Z1025,Z4668,Z1025,Z1025⟩,⟨(R u100 Z1753 100),(R (R Z5369 u20 20) u120 120),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2602 113),Z6428,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z323,Z3976,(R Z7629 u64 64),Z323⟩,⟨Z1192,Z4827,Z1192,Z1192⟩,⟨(R u104 Z2071 104),Z5606,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2841,Z6576,Z2841,Z2841⟩⟩,⟨⟨Z524,(R Z4208 u79 79),Z7764,Z524⟩,⟨Z1369,Z4974,Z1369,Z1369⟩,⟨Z2240,Z6020,Z2240,Z2240⟩,⟨Z3158,Z6741,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3540,(R Z7106 u64 64),(R u65 Z34 65)⟩,⟨(R u16 Z802 16),Z4442,(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R u93 Z1527 93),(R Z5262 u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2490 49),(R Z6232 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u100 Z185 100),Z3758,Z7363,(R u100 Z185 100)⟩,⟨(R u93 Z1070 93),(R Z4743 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5422,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u100 Z2670 100),(R Z6460 u88 88),(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨(R u16 Z364 16),Z4008,(R Z7667 u88 88),(R u16 Z364 16)⟩,⟨Z1221,Z4853,Z1221,Z1221⟩,⟨Z2145,Z5700,Z2145,Z2145⟩,⟨(R u113 Z2934 113),Z6636,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z563 u79 79),(R Z4235 u79 79),Z7819,(R Z563 u79 79)⟩,⟨Z1404,Z5024,Z1404,Z1404⟩,⟨(R u100 Z2277 100),Z6060,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6802,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,Z7154,(R u65 Z67 65)⟩,⟨Z923,(R Z4500 u120 120),Z923,Z923⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5294 u79 79) u120 120),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2521 113),Z6280,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z257,Z3816,(R Z7501 u88 88),Z257⟩,⟨Z1117,(R Z4779 u79 79),Z1117,Z1117⟩,⟨(R u45 Z1873 45),Z5475,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2754,Z6496,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z441 65),(R Z4055 u79 79),(R (R Z7686 u64 64) u88 88),(R u65 Z441 65)⟩,⟨Z1309,(R Z4890 u120 120),Z1309,Z1309⟩,⟨Z2183,(R Z5853 u120 120),Z2183,Z2183⟩,⟨(R Z2995 u124 124),Z6668,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z580,(R Z4268 u20 20),(R Z7836 u64 64),Z580⟩,⟨(R u60 Z1429 60),(R (R Z5197 u20 20) u79 79),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2318 109),(R Z6098 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3331,(R Z6877 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,Z7224,(R u1 Z104 1)⟩,⟨Z968,Z4614,Z968,Z968⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5327 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),Z6386,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3868,Z7557,(R Z295 u78 78)⟩,⟨Z1151,Z4801,Z1151,Z1151⟩,⟨(R u104 Z1963 104),Z5537,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u63 Z2792 63),Z6536,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z489,Z4102,Z7720,Z489⟩,⟨Z1344,(R Z4935 u79 79),Z1344,Z1344⟩,⟨Z2211,(R Z5984 u88 88),Z2211,Z2211⟩,⟨(R u60 Z3054 60),Z6704,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z613 u80 80),Z4316,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1470 29),(R Z5217 u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6148,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3385,Z6952,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,Z7029,(R u65 Z21 65)⟩,⟨(R u16 Z784 16),Z4388,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1499 93),(R Z5245 u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6206,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z173,Z3718,(R Z7320 u88 88),Z173⟩,⟨Z1035,(R Z4696 u120 120),Z1035,Z1035⟩,⟨Z1765,(R (R (R Z5393 u20 20) u103 103) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2612 113),Z6436,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z3986 u20 20),(R Z7636 u88 88),(R (R Z348 u79 79) u103 103)⟩,⟨(R Z1197 u88 88),Z4833,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2084 45),Z5632,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2861 u40 40) u64 64),Z6584,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z531,(R Z4218 u79 79),Z7779,Z531⟩,⟨Z1380,Z4991,Z1380,Z1380⟩,⟨(R u60 Z2245 60),(R Z6028 u64 64),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3183 u61 61),Z6745,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3547,(R Z7115 u88 88),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4450,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1533 93),(R Z5278 u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2508 113),(R Z6246 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z194,Z3763,Z7379,Z194⟩,⟨(R u93 Z1083 93),(R Z4747 u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z5435 u103 103),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u113 Z2708 113),(R Z6472 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z380,(R Z4020 u103 103),(R Z7671 u88 88),Z380⟩,⟨(R Z1227 u20 20),(R Z4868 u103 103),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2154,Z5733,Z2154,Z2154⟩,⟨(R u60 Z2949 60),Z6644,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z567,(R (R Z4240 u79 79) u120 120),Z7823,Z567⟩,⟨Z1409,(R (R Z5032 u103 103) u120 120),Z1409,Z1409⟩,⟨(R u100 Z2286 100),Z6068,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z6822 u88 88),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,Z7161,(R u65 Z71 65)⟩,⟨Z930,Z4528,Z930,Z930⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5301 u79 79),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u49 Z2525 49),Z6350,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u14 Z264 14),Z3826,(R Z7506 u88 88),(R u14 Z264 14)⟩,⟨Z1128,(R Z4785 u20 20),Z1128,Z1128⟩,⟨(R u109 Z1906 109),(R Z5483 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2769,Z6510,Z2769,Z2769⟩⟩,⟨⟨Z455,Z4065,Z7699,Z455⟩,⟨Z1316,(R Z4899 u120 120),Z1316,Z1316⟩,⟨Z2187,Z5956,Z2187,Z2187⟩,⟨(R u60 Z3003 60),Z6676,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z585,(R (R Z4282 u20 20) u103 103),(R Z7841 u64 64),Z585⟩,⟨Z1442,(R (R Z5202 u20 20) u79 79),Z1442,Z1442⟩,⟨(R u109 Z2322 109),Z6114,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3339,Z6890,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,(R Z7236 u88 88),(R u65 Z118 65)⟩,⟨Z972,(R Z4627 u103 103),Z972,Z972⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5335 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2558 113),(R Z6398 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3876,Z7562,(R Z299 u78 78)⟩,⟨Z1156,Z4806,Z1156,Z1156⟩,⟨Z1989,(R Z5561 u103 103),Z1989,Z1989⟩,⟨Z2797,Z6548,Z2797,Z2797⟩⟩,⟨⟨Z501,Z4114,Z7724,Z501⟩,⟨Z1350,(R (R Z4944 u20 20) u103 103),Z1350,Z1350⟩,⟨Z2224,Z5992,Z2224,Z2224⟩,⟨(R u60 Z3061 60),(R Z6712 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z617 u80 80),Z4326,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5223 u79 79),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2356 109),Z6158,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3422,(R Z6975 u88 88),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R Z7035 u64 64),(R u65 Z25 65)⟩,⟨(R u16 (R u14 Z788 14) 16),Z4402,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5251 u79 79),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u16 Z2442 16),Z6214,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨(R u100 Z177 100),Z3726,(R Z7334 u88 88),(R u100 Z177 100)⟩,⟨Z1039,(R Z4716 u120 120),Z1039,Z1039⟩,⟨(R u100 Z1799 100),(R (R Z5399 u20 20) u120 120),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2616 113),Z6444,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3994,(R Z7640 u88 88),(R (R Z352 u79 79) u103 103)⟩,⟨Z1203,(R Z4841 u103 103),Z1203,Z1203⟩,⟨(R u109 Z2116 109),Z5658,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2866 u40 40) u64 64),Z6592,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z542,(R (R Z4223 u79 79) u103 103),Z7783,Z542⟩,⟨Z1385,Z5003,Z1385,Z1385⟩,⟨(R u60 Z2258 60),Z6038,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3198,Z6757,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3564,Z7122,(R u1 Z43 1)⟩,⟨Z900,(R Z4482 u103 103),Z900,Z900⟩,⟨(R u29 Z1555 29),(R Z5283 u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),Z6256,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3793,(R Z7387 u64 64),(R u65 Z226 65)⟩,⟨Z1098,(R Z4770 u79 79),Z1098,Z1098⟩,⟨(R u100 Z1859 100),Z5441,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2720 113),(R Z6480 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4033 u120 120),(R Z7676 u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1267 29),Z4874,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2159,Z5745,Z2159,Z2159⟩,⟨Z2965,(R Z6652 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u16 Z572 16),(R Z4254 u20 20),Z7827,(R u16 Z572 16)⟩,⟨Z1413,Z5045,Z1413,Z1413⟩,⟨(R u45 Z2299 45),Z6080,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z6827 u88 88),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3620,(R Z7169 u64 64),(R u1 Z90 1)⟩,⟨Z934,(R Z4539 u120 120),Z934,Z934⟩,⟨Z1639,(R Z5313 u20 20),Z1639,Z1639⟩,⟨(R u49 Z2530 49),Z6362,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z276,Z3831,(R Z7510 u88 88),Z276⟩,⟨(R Z1142 u88 88),(R Z4790 u20 20),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1931,Z5501,Z1931,Z1931⟩,⟨(R Z2781 u120 120),Z6518,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z469,Z4076,Z7712,Z469⟩,⟨Z1327,(R Z4925 u79 79),Z1327,Z1327⟩,⟨Z2197,Z5964,Z2197,Z2197⟩,⟨(R u63 Z3018 63),Z6684,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z599,(R Z4293 u20 20),(R Z7845 u64 64),Z599⟩,⟨Z1450,(R Z5208 u79 79),Z1450,Z1450⟩,⟨(R u109 Z2326 109),(R Z6124 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3353,Z6896,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3675,Z7243,(R u65 Z128 65)⟩,⟨Z985,(R (R Z4635 u103 103) u120 120),Z985,Z985⟩,⟨Z1712,(R Z5350 u20 20),Z1712,Z1712⟩,⟨(R u49 Z2577 49),Z6408,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z310,Z3880,(R (R Z7577 u64 64) u88 88),Z310⟩,⟨Z1165,Z4814,Z1165,Z1165⟩,⟨Z1996,Z5567,Z1996,Z1996⟩,⟨(R u63 Z2807 63),Z6556,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4196 u79 79),(R Z7729 u64 64),(R Z508 u78 78)⟩,⟨Z1355,Z4957,Z1355,Z1355⟩,⟨Z2231,Z6004,Z2231,Z2231⟩,⟨(R u60 Z3068 60),Z6722,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u16 (R u14 Z684 14) 16),(R Z4338 u103 103),(R u16 (R u14 Z684 14) 16),(R u16 (R u14 Z684 14) 16)⟩,⟨(R u93 Z1487 93),(R Z5229 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2361 109),Z6172,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3454,Z6985,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3463,Z7016,(R u1 Z8 1)⟩,⟨(R Z750 u13 13),Z4352,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1492 93),(R Z5236 u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6188 u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨(R Z162 u20 20),Z3686,Z7273,(R Z162 u20 20)⟩,⟨Z1019,Z4652,Z1019,Z1019⟩,⟨(R Z1735 u36 36),(R (R Z5365 u20 20) u103 103),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2589 49),Z6422,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z320,Z3885,Z7625,Z320⟩,⟨Z1173,Z4821,Z1173,Z1173⟩,⟨Z2003,Z5593,Z2003,Z2003⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z6566 u64 64),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z518,(R Z4203 u79 79),Z7735,Z518⟩,⟨Z1360,Z4968,Z1360,Z1360⟩,⟨Z2237,Z6014,Z2237,Z2237⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6729,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3533,(R Z7083 u88 88),(R u65 Z30 65)⟩,⟨(R u16 (R u14 Z793 14) 16),Z4422,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5259 u79 79),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u104 Z2475 104),Z6224,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨(R u100 Z182 100),Z3738,Z7349,(R u100 Z182 100)⟩,⟨(R u29 Z1050 29),Z4739,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u100 Z1847 100),(R (R Z5413 u20 20) u120 120),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u60 Z2639 60),(R Z6454 u88 88),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u16 Z358 16),Z4004,(R Z7653 u88 88),(R u16 Z358 16)⟩,⟨Z1215,Z4850,Z1215,Z1215⟩,⟨Z2136,Z5693,Z2136,Z2136⟩,⟨(R u113 Z2927 113),Z6630,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z560 u79 79),(R Z4230 u79 79),(R Z7790 u64 64),(R Z560 u79 79)⟩,⟨Z1400,(R Z5008 u120 120),Z1400,Z1400⟩,⟨Z2272,(R Z6054 u88 88),Z2272,Z2272⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6777,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3575,Z7141,(R u65 Z64 65)⟩,⟨Z920,Z4494,Z920,Z920⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5290 u79 79) u103 103),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2517 113),Z6272,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z244,Z3803,(R Z7396 u64 64),Z244⟩,⟨Z1111,(R (R Z4776 u79 79) u103 103),Z1111,Z1111⟩,⟨(R u100 Z1864 100),Z5455,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2748,(R (R Z6490 u64 64) u88 88),Z2748,Z2748⟩⟩,⟨⟨(R Z429 u13 13),Z4043,(R Z7683 u88 88),(R Z429 u13 13)⟩,⟨(R u93 Z1293 93),(R Z4885 u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2178,Z5841,Z2178,Z2178⟩,⟨Z2991,Z6662,Z2991,Z2991⟩⟩,⟨⟨(R u16 Z577 16),(R Z4264 u20 20),(R Z7832 u64 64),(R u16 Z577 16)⟩,⟨(R u60 Z1423 60),(R (R Z5194 u20 20) u79 79),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2314 109),Z6092,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3321,Z6867,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3639,Z7210,(R u1 Z101 1)⟩,⟨(R Z960 u20 20),(R Z4606 u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5322 u20 20),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),Z6378,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z289,Z3860,Z7532,Z289⟩,⟨(R Z1147 u88 88),(R Z4797 u20 20),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 Z1953 104),Z5527,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R Z2786 u120 120),(R Z6530 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u14 Z478 14),Z4098,(R Z7717 u64 64),(R u14 Z478 14)⟩,⟨Z1335,(R Z4931 u79 79),Z1335,Z1335⟩,⟨Z2207,Z5978,Z2207,Z2207⟩,⟨(R Z3049 u124 124),Z6696,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z607,(R Z4306 u20 20),(R Z7851 u64 64),Z607⟩,⟨(R Z1463 u124 124),(R (R Z5214 u79 79) u103 103),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6136,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3373,(R Z6931 u64 64),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,Z7022,(R u1 Z18 1)⟩,⟨(R u16 (R u14 Z781 14) 16),Z4370,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u93 Z1496 93),(R Z5241 u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2395 45),Z6196,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3710,(R Z7291 u64 64),(R (R Z166 u20 20) u36 36)⟩,⟨Z1029,Z4676,Z1029,Z1029⟩,⟨(R u100 Z1754 100),(R Z5385 u20 20),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2603 113),Z6430,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z329,(R Z3982 u79 79),Z7630,Z329⟩,⟨Z1193,Z4829,Z1193,Z1193⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5620,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z2844,Z6578,Z2844,Z2844⟩⟩,⟨⟨Z525,(R Z4210 u79 79),Z7776,Z525⟩,⟨Z1370,(R Z4975 u120 120),Z1370,Z1370⟩,⟨Z2241,Z6022,Z2241,Z2241⟩,⟨(R (R Z3180 u61 61) u64 64),Z6742,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3543,(R Z7107 u88 88),Z35⟩,⟨(R u49 (R u1 Z840 1) 49),Z4444,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1528 93),(R Z5263 u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2505 49),Z6238,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3759,Z7364,(R u100 Z186 100)⟩,⟨(R u93 Z1076 93),Z4744,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1852 100),Z5426,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6466 u88 88),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z365,Z4015,(R Z7668 u88 88),Z365⟩,⟨(R Z1222 u20 20),Z4854,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2147,Z5720,Z2147,Z2147⟩,⟨(R u113 Z2939 113),Z6638,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4236 u79 79),Z7820,(R Z564 u79 79)⟩,⟨Z1406,(R Z5025 u120 120),Z1406,Z1406⟩,⟨(R u100 Z2279 100),Z6062,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6805 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3593,Z7155,(R u65 Z68 65)⟩,⟨Z924,Z4506,Z924,Z924⟩,⟨(R u93 Z1580 93),(R Z5296 u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2522,Z6282,Z2522,Z2522⟩⟩,⟨⟨(R u14 Z261 14),Z3817,(R Z7502 u88 88),(R u14 Z261 14)⟩,⟨Z1118,(R (R Z4780 u79 79) u120 120),Z1118,Z1118⟩,⟨(R u45 Z1879 45),Z5476,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2757,Z6498,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z446 65),(R Z4056 u79 79),(R (R Z7687 u64 64) u88 88),(R u65 Z446 65)⟩,⟨Z1310,Z4892,Z1310,Z1310⟩,⟨Z2184,(R Z5858 u120 120),Z2184,Z2184⟩,⟨(R Z2996 u124 124),(R Z6670 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4272 u20 20),Z7838,(R u16 Z582 16)⟩,⟨(R Z1434 u20 20),(R (R Z5199 u20 20) u79 79),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2319 109),Z6102,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3333,Z6878,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3645,(R Z7233 u88 88),(R u65 Z115 65)⟩,⟨Z969,Z4615,Z969,Z969⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5329 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),Z6390,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z296,Z3873,Z7558,Z296⟩,⟨Z1153,Z4802,Z1153,Z1153⟩,⟨(R u104 Z1966 104),(R Z5538 u120 120),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2794,Z6542,Z2794,Z2794⟩⟩,⟨⟨Z495,Z4104,Z7721,Z495⟩,⟨Z1347,(R Z4937 u20 20),Z1347,Z1347⟩,⟨Z2212,Z5986,Z2212,Z2212⟩,⟨(R u60 Z3055 60),(R Z6706 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z614 u80 80),Z4318,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1473 29),(R (R Z5218 u79 79) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2337 45),Z6150,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3408,Z6954,Z3408,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,(R Z7030 u64 64),(R u65 Z22 65)⟩,⟨(R u16 Z785 16),(R Z4391 u103 103),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1500,(R Z5247 u79 79),Z1500,Z1500⟩,⟨(R u109 Z2409 109),Z6208,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u100 Z174 100),Z3719,Z7330,(R u100 Z174 100)⟩,⟨(R Z1036 u88 88),Z4702,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1788 u36 36),(R (R Z5395 u20 20) u103 103),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2613 113),Z6438,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z349 u103 103),(R Z3988 u20 20),(R Z7637 u88 88),(R Z349 u103 103)⟩,⟨(R Z1198 u88 88),(R Z4834 u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2089 45),Z5633,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2862 u64 64),Z6586,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z533,(R Z4219 u79 79),Z7780,Z533⟩,⟨Z1382,(R Z4994 u103 103),Z1382,Z1382⟩,⟨(R u60 Z2248 60),Z6030,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3195,Z6746,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3550,(R Z7116 u88 88),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4452,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1535 93),(R Z5279 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2509 113),(R Z6248 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3764,Z7381,(R u1 Z195 1)⟩,⟨(R u93 Z1088 93),Z4749,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5436,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u113 Z2713 113),(R Z6474 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u104 Z383 104),Z4028,(R (R Z7672 u64 64) u88 88),(R u104 Z383 104)⟩,⟨Z1254,Z4869,Z1254,Z1254⟩,⟨Z2156,Z5736,Z2156,Z2156⟩,⟨(R u60 Z2958 60),Z6646,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z569,(R Z4246 u79 79),Z7824,Z569⟩,⟨Z1410,Z5037,Z1410,Z1410⟩,⟨(R Z2291 u124 124),Z6074,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z6824 u88 88),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z87,Z3614,Z7165,Z87⟩,⟨Z931,Z4534,Z931,Z931⟩,⟨Z1606,(R (R Z5303 u79 79) u120 120),Z1606,Z1606⟩,⟨(R u49 Z2526 49),(R Z6354 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u14 Z265 14),Z3827,(R Z7507 u88 88),(R u14 Z265 14)⟩,⟨Z1138,(R Z4786 u20 20),Z1138,Z1138⟩,⟨(R u109 Z1917 109),Z5489,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2778,Z6512,Z2778,Z2778⟩⟩,⟨⟨Z459,Z4066,Z7700,Z459⟩,⟨Z1321,(R (R Z4921 u20 20) u79 79),Z1321,Z1321⟩,⟨Z2188,Z5958,Z2188,Z2188⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6678,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z593,(R (R Z4283 u20 20) u103 103),(R Z7842 u64 64),Z593⟩,⟨Z1444,(R (R Z5203 u20 20) u79 79),Z1444,Z1444⟩,⟨(R u109 Z2323 109),Z6118,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3341,Z6892,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3665,(R (R Z7237 u64 64) u88 88),(R u65 Z125 65)⟩,⟨Z979,(R Z4631 u103 103),Z979,Z979⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5336 u20 20) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2574,(R Z6400 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z300,Z3877,(R Z7565 u64 64),Z300⟩,⟨Z1158,Z4808,Z1158,Z1158⟩,⟨Z1990,(R (R Z5562 u103 103) u120 120),Z1990,Z1990⟩,⟨(R u63 Z2802 63),Z6550,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z505,(R (R Z4190 u20 20) u79 79),Z7725,Z505⟩,⟨Z1352,(R Z4945 u20 20),Z1352,Z1352⟩,⟨Z2225,Z5994,Z2225,Z2225⟩,⟨(R u60 Z3062 60),Z6713,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4328,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1484 93),(R Z5224 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2357 109),Z6162,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3427,(R Z6977 u88 88),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,(R Z7056 u88 88),(R u65 Z26 65)⟩,⟨(R u16 (R u14 Z789 14) 16),Z4404,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u29 Z1504 29),(R Z5252 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6216,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨Z178,Z3729,(R Z7336 u88 88),Z178⟩,⟨(R Z1040 u88 88),(R Z4734 u79 79),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u100 Z1800 100),(R Z5401 u20 20),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2617 113),(R Z6446 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z353,Z3996,(R Z7641 u88 88),Z353⟩,⟨Z1204,Z4843,Z1204,Z1204⟩,⟨(R u109 Z2121 109),Z5673,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2893,Z6594,Z2893,Z2893⟩⟩,⟨⟨Z546,(R (R Z4224 u79 79) u103 103),Z7784,Z546⟩,⟨Z1389,(R Z5004 u103 103),Z1389,Z1389⟩,⟨(R u60 Z2261 60),Z6040,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3199,Z6760,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3566,Z7124,(R u1 Z44 1)⟩,⟨(R Z904 u20 20),(R Z4483 u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1556 29),(R (R Z5285 u79 79) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2513 113),Z6258,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3794,Z7390,(R u65 Z227 65)⟩,⟨Z1101,(R Z4771 u79 79),Z1101,Z1101⟩,⟨(R u100 Z1860 100),Z5443,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2726 113),(R Z6482 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z406,(R Z4034 u120 120),(R (R Z7677 u64 64) u88 88),Z406⟩,⟨(R u93 Z1281 93),(R (R Z4879 u103 103) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2171,(R Z5807 u120 120),Z2171,Z2171⟩,⟨Z2978,Z6654,Z2978,Z2978⟩⟩,⟨⟨Z573,(R Z4256 u20 20),Z7828,Z573⟩,⟨Z1414,(R Z5047 u120 120),Z1414,Z1414⟩,⟨(R u45 Z2302 45),Z6082,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3317,(R (R Z6828 u64 64) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,Z7170,(R u1 Z91 1)⟩,⟨Z936,(R Z4540 u120 120),Z936,Z936⟩,⟨Z1645,(R Z5314 u20 20),Z1645,Z1645⟩,⟨(R u49 Z2531 49),Z6366,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z277,Z3840,(R (R Z7511 u64 64) u88 88),Z277⟩,⟨(R Z1143 u88 88),(R (R Z4791 u20 20) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1943,Z5514,Z1943,Z1943⟩,⟨(R Z2782 u120 120),Z6520,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u14 Z471 14),Z4080,Z7713,(R u14 Z471 14)⟩,⟨Z1328,(R Z4926 u79 79),Z1328,Z1328⟩,⟨Z2198,Z5966,Z2198,Z2198⟩,⟨Z3045,(R Z6686 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z600,(R Z4294 u20 20),Z7846,Z600⟩,⟨Z1451,(R Z5209 u79 79),Z1451,Z1451⟩,⟨(R u109 Z2328 109),Z6126,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3355,Z6897,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3677,Z7244,(R u65 Z129 65)⟩,⟨Z986,(R (R Z4636 u103 103) u120 120),Z986,Z986⟩,⟨Z1729,(R Z5357 u20 20),Z1729,Z1729⟩,⟨(R u49 Z2578 49),Z6410,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z314,Z3881,Z7579,Z314⟩,⟨Z1167,Z4815,Z1167,Z1167⟩,⟨(R Z1998 u40 40),Z5572,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2810,Z6558,Z2810,Z2810⟩⟩,⟨⟨Z509,(R Z4198 u79 79),Z7730,Z509⟩,⟨Z1356,(R Z4958 u103 103),Z1356,Z1356⟩,⟨Z2232,Z6006,Z2232,Z2232⟩,⟨(R u60 Z3072 60),Z6724,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R Z4340 u103 103),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨(R u93 Z1488 93),(R Z5230 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2363 109),Z6178,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3456,Z6986,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3465,Z7017,(R u1 Z9 1)⟩,⟨(R u16 (R u14 Z778 14) 16),(R Z4354 u120 120),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u93 Z1493 93),(R Z5238 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2386 45),Z6190,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z163 u36 36),Z3688,Z7275,(R Z163 u36 36)⟩,⟨Z1023,Z4656,Z1023,Z1023⟩,⟨(R Z1736 u36 36),(R Z5366 u20 20),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2590 49),Z6424,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z321,Z3886,(R Z7626 u64 64),Z321⟩,⟨Z1187,(R Z4822 u120 120),Z1187,Z1187⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5601,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z6568 u64 64),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z519,(R Z4206 u79 79),Z7761,Z519⟩,⟨Z1362,(R Z4971 u103 103),Z1362,Z1362⟩,⟨Z2238,Z6016,Z2238,Z2238⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6737,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3536,(R Z7095 u88 88),(R u65 Z31 65)⟩,⟨(R u16 Z794 16),Z4434,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u29 Z1509 29),(R (R Z5260 u79 79) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u104 Z2478 104),Z6228,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨(R u100 Z183 100),Z3739,(R Z7352 u64 64),(R u100 Z183 100)⟩,⟨(R u29 Z1056 29),Z4740,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5418,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R (R Z2651 u20 20) u36 36),(R Z6456 u88 88),(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩⟩,⟨⟨Z359,Z4006,(R Z7655 u88 88),Z359⟩,⟨Z1216,(R Z4851 u103 103),Z1216,Z1216⟩,⟨Z2138,(R Z5694 u120 120),Z2138,Z2138⟩,⟨(R u113 Z2928 113),Z6632,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z561 u79 79),(R Z4232 u79 79),Z7792,(R Z561 u79 79)⟩,⟨Z1401,Z5010,Z1401,Z1401⟩,⟨(R u100 Z2273 100),(R Z6056 u88 88),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6778 u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3585,Z7143,(R u65 Z65 65)⟩,⟨Z921,Z4496,Z921,Z921⟩,⟨(R u29 Z1567 29),(R Z5292 u79 79),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2518 113),Z6274,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z247,Z3811,(R Z7397 u64 64),Z247⟩,⟨Z1114,(R Z4777 u79 79),Z1114,Z1114⟩,⟨(R u100 Z1868 100),Z5459,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2749,(R (R Z6492 u64 64) u88 88),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z434 65),Z4044,(R (R Z7684 u64 64) u88 88),(R u65 Z434 65)⟩,⟨Z1304,Z4887,Z1304,Z1304⟩,⟨Z2180,(R Z5843 u120 120),Z2180,Z2180⟩,⟨(R Z2993 u124 124),Z6664,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 Z578 16),(R Z4265 u20 20),Z7833,(R u16 Z578 16)⟩,⟨Z1425,(R (R Z5195 u20 20) u79 79),Z1425,Z1425⟩,⟨(R u109 Z2316 109),Z6094,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3325,Z6874,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3641,Z7212,(R u1 Z102 1)⟩,⟨Z962,(R Z4607 u120 120),Z962,Z962⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5323 u20 20) u120 120),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),Z6382,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z292,Z3861,Z7533,Z292⟩,⟨Z1148,Z4799,Z1148,Z1148⟩,⟨(R u104 Z1954 104),(R Z5528 u120 120),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2787,(R Z6532 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z483,Z4099,Z7718,Z483⟩,⟨Z1336,(R Z4932 u79 79),Z1336,Z1336⟩,⟨Z2209,Z5980,Z2209,Z2209⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6698 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z611,(R Z4308 u20 20),(R Z7852 u64 64),Z611⟩,⟨(R u29 Z1468 29),(R Z5215 u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2334 45),Z6142,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3375,(R Z6947 u88 88),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,Z7024,(R u65 Z19 65)⟩,⟨(R u16 Z782 16),Z4374,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 Z1497 93),(R Z5242 u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6198,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3715,(R Z7308 u88 88),(R (R Z167 u20 20) u36 36)⟩,⟨Z1030,(R Z4694 u120 120),Z1030,Z1030⟩,⟨Z1756,(R Z5388 u20 20),Z1756,Z1756⟩,⟨(R u113 Z2604 113),Z6432,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z332,(R Z3983 u79 79),(R Z7631 u64 64),Z332⟩,⟨(R Z1195 u88 88),Z4831,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),(R Z5627 u103 103),(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨Z2847,Z6580,Z2847,Z2847⟩⟩,⟨⟨Z528,(R Z4211 u79 79),Z7777,Z528⟩,⟨Z1374,Z4980,Z1374,Z1374⟩,⟨Z2242,Z6024,Z2242,Z2242⟩,⟨(R (R Z3181 u61 61) u64 64),Z6743,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,(R Z7111 u88 88),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4446,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1530 93),(R (R Z5264 u79 79) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2506 113),Z6242,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3761,(R Z7369 u64 64),(R u100 Z187 100)⟩,⟨(R u93 Z1077 93),Z4745,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1853 100),(R Z5427 u120 120),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2682 49),(R Z6468 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z367 16),Z4016,(R Z7669 u88 88),(R u16 Z367 16)⟩,⟨(R Z1224 u20 20),(R Z4855 u120 120),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2150,(R Z5727 u103 103),Z2150,Z2150⟩,⟨Z2942,Z6640,Z2942,Z2942⟩⟩,⟨⟨Z565,(R (R Z4238 u79 79) u120 120),Z7821,Z565⟩,⟨Z1407,(R Z5030 u103 103),Z1407,Z1407⟩,⟨Z2281,Z6064,Z2281,Z2281⟩,⟨Z3306,Z6814,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3595,Z7156,(R u65 Z69 65)⟩,⟨Z925,Z4519,Z925,Z925⟩,⟨(R u93 Z1581 93),(R Z5298 u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2523 49),Z6284,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u14 Z262 14),Z3821,(R Z7503 u88 88),(R u14 Z262 14)⟩,⟨Z1119,(R Z4782 u79 79),Z1119,Z1119⟩,⟨(R u45 Z1886 45),(R Z5477 u120 120),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2759,Z6500,Z2759,Z2759⟩⟩,⟨⟨(R u65 Z447 65),(R Z4058 u20 20),Z7688,(R u65 Z447 65)⟩,⟨Z1311,(R Z4894 u120 120),Z1311,Z1311⟩,⟨Z2185,(R Z5864 u120 120),Z2185,Z2185⟩,⟨(R Z2998 u124 124),(R Z6672 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 Z583 16),(R Z4278 u20 20),(R Z7839 u64 64),(R u16 Z583 16)⟩,⟨Z1440,(R (R (R Z5200 u20 20) u79 79) u103 103),Z1440,Z1440⟩,⟨(R u109 Z2320 109),Z6106,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3335,(R Z6880 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3647,(R Z7234 u88 88),(R u65 Z116 65)⟩,⟨Z970,Z4616,Z970,Z970⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5332 u20 20) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2556 113),Z6394,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3874,Z7559,(R Z297 u78 78)⟩,⟨Z1154,Z4804,Z1154,Z1154⟩,⟨Z1969,Z5554,Z1969,Z1969⟩,⟨(R u63 Z2795 63),Z6544,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z499,(R Z4106 u120 120),(R Z7722 u64 64),Z499⟩,⟨Z1348,(R Z4939 u20 20),Z1348,Z1348⟩,⟨Z2214,Z5988,Z2214,Z2214⟩,⟨(R u60 Z3056 60),(R Z6708 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z615,Z4319,Z615,Z615⟩,⟨(R u29 Z1474 29),(R Z5220 u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6154,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3413,Z6956,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,Z7032,(R u65 Z23 65)⟩,⟨(R u16 Z786 16),(R Z4392 u103 103),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u29 Z1501 29),(R Z5249 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u127 127),Z6210,(R (R (R Z2433 u79 79) u103 103) u127 127),(R (R (R Z2433 u79 79) u103 103) u127 127)⟩⟩,⟨⟨Z175,Z3722,(R Z7331 u64 64),Z175⟩,⟨(R Z1037 u88 88),Z4704,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1789 u36 36),(R Z5397 u20 20),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2614 113),Z6440,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3990,(R Z7638 u88 88),(R (R Z350 u79 79) u103 103)⟩,⟨(R Z1199 u88 88),Z4836,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2110 109),(R Z5643 u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2864 u40 40) u64 64),Z6588,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z534,(R Z4220 u79 79),(R Z7781 u64 64),Z534⟩,⟨Z1383,Z4996,Z1383,Z1383⟩,⟨(R u60 Z2252 60),Z6034,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3196,Z6748,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3551,(R (R Z7117 u64 64) u88 88),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4454 u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1553,(R Z5280 u79 79),Z1553,Z1553⟩,⟨(R u113 Z2510 113),Z6252,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z218 u13 13),Z3765,(R Z7382 u64 64),(R Z218 u13 13)⟩,⟨Z1095,(R (R Z4768 u20 20) u79 79),Z1095,Z1095⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5438,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u113 Z2714 113),(R Z6476 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u104 Z386 104),Z4030,(R Z7674 u88 88),(R u104 Z386 104)⟩,⟨(R u29 Z1255 29),Z4871,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2157,Z5738,Z2157,Z2157⟩,⟨(R u60 Z2959 60),Z6648,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4247 u79 79),Z7825,(R u16 Z570 16)⟩,⟨Z1411,Z5042,Z1411,Z1411⟩,⟨(R u45 Z2297 45),Z6076,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z6825 u88 88),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨Z88,Z3615,Z7167,Z88⟩,⟨Z932,Z4536,Z932,Z932⟩,⟨(R u16 Z1623 16),(R Z5305 u79 79),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2528 49),(R Z6356 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u14 Z267 14),Z3829,(R Z7508 u88 88),(R u14 Z267 14)⟩,⟨Z1139,(R Z4787 u20 20),Z1139,Z1139⟩,⟨(R Z1920 u103 103),Z5494,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2779,Z6514,Z2779,Z2779⟩⟩,⟨⟨(R u14 Z460 14),Z4070,Z7701,(R u14 Z460 14)⟩,⟨Z1322,(R Z4922 u79 79),Z1322,Z1322⟩,⟨Z2189,Z5960,Z2189,Z2189⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6680,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z594,(R (R Z4284 u20 20) u103 103),Z7843,Z594⟩,⟨Z1445,(R (R (R Z5204 u20 20) u79 79) u120 120),Z1445,Z1445⟩,⟨(R u109 Z2324 109),Z6120,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3351,Z6894,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3671,Z7239,(R u65 Z126 65)⟩,⟨Z983,(R Z4632 u103 103),Z983,Z983⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5345 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2575,(R Z6402 u88 88),Z2575,Z2575⟩⟩,⟨⟨Z308,Z3878,(R Z7567 u88 88),Z308⟩,⟨Z1160,(R Z4809 u120 120),Z1160,Z1160⟩,⟨Z1994,(R Z5564 u103 103),Z1994,Z1994⟩,⟨(R u63 Z2804 63),Z6552,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4192 u20 20) u79 79),(R Z7726 u64 64),(R Z506 u78 78)⟩,⟨Z1353,(R Z4947 u20 20),Z1353,Z1353⟩,⟨Z2229,Z5996,Z2229,Z2229⟩,⟨(R u60 Z3066 60),Z6715,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4334,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1485 93),(R (R Z5227 u79 79) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2358 109),Z6164,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3451,(R Z6979 u88 88),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3527,Z7059,(R u65 Z27 65)⟩,⟨(R u16 (R u14 Z790 14) 16),(R Z4406 u120 120),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u29 Z1505 29),(R Z5253 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u104 Z2466 104),Z6218,(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨Z179,Z3733,(R Z7341 u88 88),Z179⟩,⟨(R Z1041 u88 88),(R Z4735 u20 20),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1817 u103 103),(R Z5403 u20 20),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2626,(R Z6448 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z354,Z3998,(R (R Z7642 u64 64) u88 88),Z354⟩,⟨Z1205,Z4844,Z1205,Z1205⟩,⟨(R u109 Z2122 109),Z5675,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),Z6596,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z547,(R Z4226 u79 79),Z7785,Z547⟩,⟨Z1394,Z5005,Z1394,Z1394⟩,⟨(R Z2264 u36 36),Z6046,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3207,(R Z6763 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3570,Z7125,(R u1 Z45 1)⟩,⟨(R Z906 u20 20),Z4486,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5286 u79 79) u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2514 113),Z6260,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3795,(R Z7391 u64 64),(R u65 Z232 65)⟩,⟨Z1102,(R Z4772 u79 79),Z1102,Z1102⟩,⟨(R u104 (R u100 Z1861 100) 104),Z5445,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨Z2731,(R Z6484 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z408 1),(R Z4035 u120 120),(R Z7679 u88 88),(R u1 Z408 1)⟩,⟨(R u93 Z1286 93),(R Z4881 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2172,Z5809,Z2172,Z2172⟩,⟨Z2979,Z6656,Z2979,Z2979⟩⟩,⟨⟨Z574,(R Z4258 u20 20),(R Z7829 u64 64),Z574⟩,⟨Z1416,Z5049,Z1416,Z1416⟩,⟨(R u45 Z2303 45),Z6086,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3318,Z6832,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,Z7181,(R u1 Z92 1)⟩,⟨(R Z957 u20 20),(R Z4591 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5318 u20 20),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),Z6368,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z283,Z3854,Z7513,Z283⟩,⟨(R Z1144 u88 88),(R Z4793 u20 20),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1945 u40 40),Z5516,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2783 u120 120),Z6522,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u14 Z472 14),(R Z4091 u103 103),Z7714,(R u14 Z472 14)⟩,⟨Z1329,(R Z4928 u79 79),Z1329,Z1329⟩,⟨Z2199,Z5968,Z2199,Z2199⟩,⟨(R (R Z3046 u124 124) u127 127),Z6690,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z601,(R Z4296 u20 20),(R Z7847 u64 64),Z601⟩,⟨Z1453,(R Z5210 u79 79),Z1453,Z1453⟩,⟨(R u45 Z2330 45),Z6130,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3357,Z6912,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3680,Z7258,(R u65 Z130 65)⟩,⟨Z988,(R Z4643 u103 103),Z988,Z988⟩,⟨Z1730,(R Z5358 u20 20),Z1730,Z1730⟩,⟨(R u49 Z2579 49),Z6412,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z316,Z3882,Z7598,Z316⟩,⟨Z1170,(R Z4818 u103 103),Z1170,Z1170⟩,⟨(R Z1999 u40 40),(R Z5573 u120 120),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6560,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4199 u79 79),(R Z7731 u64 64),(R Z510 u78 78)⟩,⟨Z1357,Z4960,Z1357,Z1357⟩,⟨Z2234,Z6008,Z2234,Z2234⟩,⟨(R (R u60 Z3073 60) u64 64),Z6726,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z686 14) 16),Z4342,(R u16 (R u14 Z686 14) 16),(R u16 (R u14 Z686 14) 16)⟩,⟨(R u93 Z1489 93),(R (R Z5231 u79 79) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2382,Z6182,Z2382,Z2382⟩,⟨Z3458,Z6987,Z3458,Z3458⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37915 ok37915)
