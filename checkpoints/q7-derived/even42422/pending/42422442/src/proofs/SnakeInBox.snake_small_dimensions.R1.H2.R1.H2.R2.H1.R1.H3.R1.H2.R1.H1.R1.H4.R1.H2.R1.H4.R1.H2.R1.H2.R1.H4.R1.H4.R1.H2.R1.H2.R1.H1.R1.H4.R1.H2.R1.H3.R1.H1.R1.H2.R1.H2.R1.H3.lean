import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s18523 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 1008892086894460956) (lf 1106053) (lf 1106053)) (node (lf 106114751783085) (lf 936845489918836784) (lf 106114751783085) (lf 106114751783085)) (lf 104576584825608356753915930) (lf 3326245)) (node (node (lf 918828892453707908) (lf 8264925065921484406828) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1564851) (lf 666610819571761164) (lf 1564851) (lf 1564851)) (lf 1925283) (lf 3383707)) (node (node (lf 8117414155484147122316) (lf 9298167929425630068808) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926681115941660810297348) (lf 135250937036836) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1135037413930401964) (lf 100066497904694)) (node (node (lf 90673421238059478307651596) (lf 138004279754856) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 7449747471) (lf 16510779624) (lf 963869282075574288))) (node (node (node (lf 106501) (lf 8265006123018195828766) (lf 106501) (lf 106501)) (node (lf 11363716799950764785700) (lf 138002669437008) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 6510321693) (lf 3473717)) (node (node (lf 3288473615) (lf 9298167914032467279916) (lf 3288473615) (lf 3288473615)) (node (lf 8389107765) (lf 10067492878) (lf 8389107765) (lf 8389107765)) (lf 16443613413) (lf 117658683621392)) (node (node (lf 1466531) (lf 137998642544652) (lf 1466531) (lf 1466531)) (node (lf 1035937878814244998) (lf 16510287990) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7449976913) (lf 116561319805012)) (node (node (lf 8707709974640019669132) (lf 130852286808174) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 6510223433) (lf 1139548161054703804) (lf 1008916274136809488))) (node (node (node (lf 581639) (lf 864786790262095912) (lf 581639) (lf 581639)) (node (lf 1396180759832092722) (lf 1071964473856475204) (lf 1396180759832092722) (lf 1396180759832092722)) (lf 16980353181) (lf 3211591)) (node (node (lf 954848892909928580) (lf 1008901982499110958) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362592287) (lf 114359276830800) (lf 4362592287) (lf 4362592287)) (lf 16577798375) (lf 107212853723164)) (node (node (lf 88859811120682653817520134) (lf 1130534357749841932) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 860233) (lf 1071957877390688292) (lf 860233) (lf 860233)) (lf 13577299093589848621104) (lf 810734797835190288)) (node (node (lf 97318524477583) (lf 16509788278) (lf 97318524477583) (lf 97318524477583)) (lf 134704470319301) (lf 794689) (lf 138546921832464))) (node (node (node (lf 11476787339) (lf 109959619084328) (lf 11476787339) (lf 11476787339)) (node (lf 106115288719541) (lf 1130534362313244752) (lf 106115288719541) (lf 106115288719541)) (lf 123709958095056) (lf 3162467)) (node (node (lf 253979) (lf 9298059838636526469184) (lf 253979) (lf 253979)) (node (lf 106115557171377) (lf 11812388912) (lf 106115557171377) (lf 106115557171377)) (lf 15906726059) (lf 138549404860456)) (node (node (lf 7046832169) (lf 1071941932995690510) (lf 7046832169) (lf 7046832169)) (node (lf 59928551661581) (lf 8707908152260916215888) (lf 59928551661581) (lf 59928551661581)) (lf 16443547829) (lf 138546786926608)) (node (node (lf 3288719405) (lf 1130512369261789222) (lf 3288719405) (lf 3288719405)) (lf 135804116066455) (lf 3375389) (lf 7896071240443822080028)))) (node (node (node (node (lf 1597573) (lf 963857187447570462) (lf 1597573) (lf 1597573)) (node (lf 12886352046) (lf 1062946279485440048) (lf 12886352046) (lf 12886352046)) (lf 2056413) (lf 3326247)) (node (node (lf 3154255887) (lf 7379562415175108132908) (lf 3154255887) (lf 3154255887)) (node (lf 1466539) (lf 9933258764) (lf 1466539) (lf 1466539)) (lf 7047258181) (lf 89620666875920)) (node (node (lf 1288081174635470874) (lf 954875279644983372) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 125908377247941) (lf 114360350015526) (lf 125908377247941) (lf 125908377247941)) (lf 1040495) (lf 105564056043584)) (node (node (lf 130303739125901) (lf 138004682408046) (lf 130303739125901) (lf 130303739125901)) (lf 12322920488879407054918) (lf 16510681272) (lf 900819985864507408))) (node (node (node (lf 4630618117) (lf 900806795349000222) (lf 4630618117) (lf 4630618117)) (node (lf 103916265447589) (lf 130854233006190) (lf 103916265447589) (lf 103916265447589)) (lf 8389369933) (lf 3473719)) (node (node (lf 5436219409) (lf 8264961095818015064110) (lf 5436219409) (lf 5436219409)) (node (lf 12953559221) (lf 96766553096206) (lf 12953559221) (lf 12953559221)) (lf 16443547813) (lf 138549404860432)) (node (node (lf 88255274414891845003001860) (lf 747682759690207244) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4899528773) (lf 114362497499206) (lf 4899528773) (lf 4899528773)) (lf 7449944113) (lf 123156242088032)) (node (node (lf 61026184060943) (lf 11812429872) (lf 61026184060943) (lf 61026184060943)) (lf 15034097868) (lf 8523800687) (lf 1008918473160097808))) (node (node (node (lf 11208351879) (lf 95665967710248) (lf 11208351879) (lf 11208351879)) (node (lf 101717107957911) (lf 1130517868967493702) (lf 101717107957911) (lf 101717107957911)) (lf 8523604055) (lf 3391821)) (node (node (lf 954862087519248516) (lf 8265006135112823734324) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8523341879) (lf 1507476) (lf 8523341879) (lf 8523341879)) (lf 16040911047) (lf 963859941058854942)) (node (node (lf 1035923583015338118) (lf 85222218645518) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107132035269) (lf 8560181054193896308774) (lf 128107132035269) (lf 128107132035269)) (lf 16443662515) (lf 1008893184392282128)) (node (node (lf 131403519221903) (lf 101166076878884) (lf 131403519221903) (lf 131403519221903)) (lf 121510330671253) (lf 3514795) (lf 85770363011100))) (node (node (node (lf 42333143965709) (lf 112158642372648) (lf 42333143965709) (lf 42333143965709)) (node (lf 105565532897460) (lf 1130533264412213352) (lf 105565532897460) (lf 105565532897460)) (lf 106994141370981130044981282) (lf 3309929)) (node (node (lf 1269899) (lf 918839885556187200) (lf 1269899) (lf 1269899)) (node (lf 106115624304816) (lf 15570485352) (lf 106115624304816) (lf 106115624304816)) (lf 8389501005) (lf 918828892922937388)) (node (node (lf 11611234443) (lf 2056340) (lf 11611234443) (lf 11611234443)) (lf 121510062301381) (lf 2023543) (lf 918828887084204048)) (node (node (lf 35737416622097) (lf 1130531060959739942) (lf 35737416622097) (lf 35737416622097)) (lf 1108003719927611542) (lf 3490077) (lf 7822320292945868685340)))) (node (node (node (node (lf 1597575) (lf 8264916051025648255006) (lf 1597575) (lf 1597575)) (node (lf 12282405043) (lf 1098975076504469552) (lf 12282405043) (lf 12282405043)) (lf 2056415) (lf 3506477)) (node (node (lf 783713206178758790) (lf 8265042159511796252716) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056347) (lf 96766418878476) (lf 2056347) (lf 2056347)) (lf 7315693605) (lf 13086556176)) (node (node (lf 855771350710796430) (lf 963886876946251860) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8412670170696942895236) (lf 107763951239216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040935654) (lf 109964250038344)) (node (node (lf 103915728511117) (lf 96767426347056) (lf 103915728511117) (lf 103915728511117)) (lf 663629) (lf 2072827) (lf 100064014286864))) (node (node (node (lf 13221601413) (lf 1008893186406088734) (lf 13221601413) (lf 13221601413)) (node (lf 134702859460773) (lf 891820488761327684) (lf 134702859460773) (lf 134702859460773)) (lf 15101305037) (lf 3350935)) (node (node (lf 14161191059) (lf 9298059828740921819182) (lf 14161191059) (lf 14161191059)) (node (lf 12685058221) (lf 130851414065166) (lf 12685058221) (lf 12685058221)) (lf 7986815079) (lf 89620666974236)) (node (node (lf 1026919682631049378) (lf 882790748511567884) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 7047028807) (lf 135253889826896) (lf 7047028807) (lf 7047028807)) (lf 7315726417) (lf 783712100156669968)) (node (node (lf 61026049777679) (lf 16845946950) (lf 61026049777679) (lf 61026049777679)) (lf 14430150867) (lf 8523849825) (lf 1008922871206674448))) (node (node (node (lf 13356032135) (lf 900825483422728232) (lf 13356032135) (lf 13356032135)) (node (lf 135802102669479) (lf 1130533262130511942) (lf 135802102669479) (lf 135802102669479)) (lf 8523603999) (lf 3408207)) (node (node (lf 819742003734659206) (lf 7379562420672666271798) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575607) (lf 15973122158) (lf 12953575607) (lf 12953575607)) (lf 15503777959) (lf 94568939094056)) (node (node (lf 2751782949) (lf 101165472792590) (lf 2751782949) (lf 2751782949)) (node (lf 127556839325892) (lf 1071964475802632260) (lf 127556839325892) (lf 127556839325892)) (lf 2007157) (lf 95660598951952)) (node (node (lf 8781442908838841073806) (lf 1071946881670430756) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1098999269653364884) (lf 3293449) (lf 8264916049926136627228))) (node (node (node (lf 95118293049483) (lf 116556688949288) (lf 95118293049483) (lf 95118293049483)) (node (lf 516139) (lf 1130537662458789992) (lf 516139) (lf 516139)) (lf 1876163) (lf 3277173)) (node (node (lf 1279072875734867994) (lf 9298167925027583557696) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 581699) (lf 1062957274266173508) (lf 581699) (lf 581699)) (lf 139104127639757) (lf 94568939765804)) (node (node (lf 8633859947400709554314) (lf 138000521658416) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 130305886822541) (lf 16577781975) (lf 94566456066064)) (node (node (lf 26941055115281) (lf 1130534359494672422) (lf 26941055115281) (lf 26941055115281)) (lf 712777) (lf 3440927) (lf 900805695837372444)))) (node (node (node (node (lf 1335443) (lf 7379508364282998194206) (lf 1335443) (lf 1335443)) (node (lf 1482805) (lf 107764488822852) (lf 1482805) (lf 1482805)) (lf 2056395) (lf 3506479)) (node (node (lf 95668115988614) (lf 918828890439909420) (lf 95668115988614) (lf 95668115988614)) (node (lf 4362575917) (lf 135249326424076) (lf 4362575917) (lf 4362575917)) (lf 15906709733) (lf 107215269134352)) (node (node (lf 319523) (lf 96767426125872) (lf 319523) (lf 319523)) (node (lf 127008023060679) (lf 134152230699056) (lf 127008023060679) (lf 127008023060679)) (lf 16040902830) (lf 112163273293900)) (node (node (lf 130303739076749) (lf 114359612391504) (lf 130303739076749) (lf 130303739076749)) (lf 663569) (lf 8389566573) (lf 1008911876090232848))) (node (node (node (lf 882795696851353733) (lf 918828887084204072) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 9002839869819446395028) (lf 1044942876092203076) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 16980353237) (lf 3195205)) (node (node (lf 117110136283283) (lf 8265096203806836424750) (lf 117110136283283) (lf 117110136283283)) (node (lf 16980091053) (lf 8781541969884674048014) (lf 16980091053) (lf 16980091053)) (lf 7449927719) (lf 954852741669879836)) (node (node (lf 1368103) (lf 1044920335097200652) (lf 1368103) (lf 1368103)) (node (lf 598085) (lf 135255903092846) (lf 598085) (lf 598085)) (lf 860241) (lf 1008892084880637968)) (node (node (lf 97318524510375) (lf 16846274670) (lf 97318524510375) (lf 97318524510375)) (lf 8929188018558074372242) (lf 8523620417) (lf 1135024762163740688))) (node (node (node (lf 9740205152083120275460) (lf 918844280247222312) (lf 9740205152083120275460) (lf 9740205152083120275460)) (node (lf 7010591510958326464662) (lf 1130531063778312272) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1843297) (lf 3473755)) (node (node (lf 963870386419851398) (lf 900819989488533558) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12819292319) (lf 1071947980712296486) (lf 12819292319) (lf 12819292319)) (lf 15638241481) (lf 112163272884264)) (node (node (lf 7046766631) (lf 936833944174329870) (lf 7046766631) (lf 7046766631)) (node (lf 1053954476615417994) (lf 8707800059272789360708) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16443662517) (lf 109955994943504)) (node (node (lf 1450033) (lf 138001058676774) (lf 1450033) (lf 1450033)) (lf 5839151175) (lf 3408145) (lf 783712105525526556))) (node (node (node (lf 918820095354028164) (lf 1135030259721961512) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1548467) (lf 1130534364192292972) (lf 1548467) (lf 1548467)) (lf 1892547) (lf 3416479)) (node (node (lf 846763051944411276) (lf 9298113886230101524552) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1728707) (lf 12349374500) (lf 1728707) (lf 1728707)) (lf 139104127393965) (lf 107214061682734)) (node (node (lf 59926403915789) (lf 138001998053446) (lf 59926403915789) (lf 59926403915789)) (lf 8707854109071898132620) (lf 16577896681) (lf 1135002771930857488)) (node (node (lf 35737416572945) (lf 882802294390292528) (lf 35737416572945) (lf 35737416572945)) (lf 1549291054145634376) (lf 3178789) (lf 8265096193911231774748))))) (node (node (node (node (node (lf 1138821) (lf 1134992876461064220) (lf 1138821) (lf 1138821)) (node (lf 105564995961004) (lf 1130517867491098672) (lf 105564995961004) (lf 105564995961004)) (lf 1827037) (lf 3162407)) (node (node (lf 1171471) (lf 8264952087519248678956) (lf 1171471) (lf 1171471)) (node (lf 1564843) (lf 78074720927756) (lf 1564843) (lf 1564843)) (lf 1990819) (lf 3441023)) (node (node (lf 1302559) (lf 1008916276150272072) (lf 1302559) (lf 1302559)) (node (lf 97926681115943859833552900) (lf 96768163708966) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 9298226494919463764140) (lf 900827140743299136)) (node (node (lf 90673421238059478307602444) (lf 129752775164012) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 7449698375) (lf 135256306679992) (lf 1008905279020367888))) (node (node (node (lf 303109) (lf 7822320294045380313118) (lf 303109) (lf 303109)) (node (lf 1387172460931489828) (lf 127555698122856) (lf 1387172460931489828) (lf 1387172460931489828)) (lf 6241820749) (lf 3359031)) (node (node (lf 5435957263) (lf 1008900882987483180) (lf 5435957263) (lf 5435957263)) (node (lf 4094009373) (lf 792716007319142414) (lf 4094009373) (lf 4094009373)) (lf 15906676933) (lf 117660831105040)) (node (node (lf 1351717) (lf 10403020812) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 108864805060676) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7449976881) (lf 117658683949142)) (node (node (lf 1433647) (lf 135250333319286) (lf 1433647) (lf 1433647)) (lf 6510223377) (lf 1139548161054572732) (lf 1135017065582231568))) (node (node (node (lf 2617368583) (lf 900815587817930792) (lf 2617368583) (lf 2617368583)) (node (lf 1396180759362289702) (lf 1130534361507938372) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 1826911) (lf 3293511)) (node (node (lf 954862087519248530) (lf 1135002772065714222) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8523358271) (lf 11007066148) (lf 8523358271) (lf 8523358271)) (lf 15638257863) (lf 878297595452440606)) (node (node (lf 127005875364007) (lf 1098963530625744908) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614661) (lf 1098979475154960420) (lf 114912455614661) (lf 114912455614661)) (lf 7986913395) (lf 819741997224149008)) (node (node (lf 131403519221927) (lf 16846340214) (lf 131403519221927) (lf 131403519221927)) (lf 117112149942421) (lf 3187075) (lf 8264852999531353325596))) (node (node (node (lf 13624270987) (lf 954875276826345512) (lf 13624270987) (lf 13624270987)) (node (lf 12416639157) (lf 1130537660848177232) (lf 12416639157) (lf 12416639157)) (lf 15101313232) (lf 3195235)) (node (node (lf 1286299) (lf 900825487046672448) (lf 1286299) (lf 1286299)) (node (lf 869299194305118384) (lf 1507478) (lf 869299194305118384) (lf 869299194305118384)) (lf 16040943819) (lf 138551552344104)) (node (node (lf 1400875) (lf 1130534357884059662) (lf 1400875) (lf 1400875)) (lf 100344827939109294114947084) (lf 16443416757) (lf 8456044560)) (node (node (lf 35737416622121) (lf 936839992360697894) (lf 35737416622121) (lf 35737416622121)) (lf 1108007568553951430) (lf 3391773) (lf 8265006121918684200988)))) (node (node (node (node (lf 1138823) (lf 1008893184392364062) (lf 1138823) (lf 1138823)) (node (lf 12886352044) (lf 1130533260654116912) (lf 12886352044) (lf 12886352044)) (lf 1810587) (lf 3375405)) (node (node (lf 3154370575) (lf 7896071249239915102252) (lf 3154370575) (lf 3154370575)) (node (lf 1466523) (lf 1062930885316018188) (lf 1466523) (lf 1466523)) (lf 7047258149) (lf 89620801110032)) (node (node (lf 10551960982613777399822) (lf 963882478899740748) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412670172896167502018) (lf 127554489745446) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 8523735087) (lf 107215269642304)) (node (node (lf 103915728511141) (lf 1269910) (lf 103915728511141) (lf 103915728511141)) (lf 12322920488879407054862) (lf 16376463544) (lf 963870381587218448))) (node (node (node (lf 4630814725) (lf 954849990877544478) (lf 4630814725) (lf 4630814725)) (node (lf 101716973625493) (lf 138004682702958) (lf 101716973625493) (lf 101716973625493)) (lf 6241755165) (lf 3359035)) (node (node (lf 10035389090457605750796) (lf 7896071250339426730030) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12953559213) (lf 12349194254) (lf 12953559213) (lf 12953559213)) (lf 15369543845) (lf 138551552344080)) (node (node (lf 88255274414894044026257412) (lf 792718755963994124) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5436416071) (lf 127556637229126) (lf 5436416071) (lf 5436416071)) (lf 909361) (lf 138549404876924)) (node (node (lf 25841409253391) (lf 1507483) (lf 25841409253391) (lf 25841409253391)) (lf 15034097864) (lf 8523800639) (lf 1135019264605519888))) (node (node (node (lf 13355835527) (lf 900818886352863272) (lf 13355835527) (lf 13355835527)) (node (lf 105015777091751) (lf 1044943975603830854) (lf 105015777091751) (lf 105015777091751)) (lf 6376054815) (lf 3457357)) (node (node (lf 100615985488019) (lf 7822320306140008218676) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228243487) (lf 13154549828) (lf 4228243487) (lf 4228243487)) (lf 16040911015) (lf 1134996726899245086)) (node (node (lf 1035927981061849222) (lf 738675560569667598) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044949476249747652) (lf 8560172052492199690288) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16577880243) (lf 1134993975837704208)) (node (node (lf 131403384938639) (lf 882795697320525860) (lf 131403384938639) (lf 131403384938639)) (lf 134704470204565) (lf 3547567) (lf 7084324429206577840156))) (node (node (node (lf 42334217707533) (lf 963886874261880872) (lf 42334217707533) (lf 42334217707533)) (node (lf 516157) (lf 1071984265065775208) (lf 516157) (lf 516157)) (lf 1892581) (lf 3285391)) (node (node (lf 1286173) (lf 9298113881832055013440) (lf 1286173) (lf 1286173)) (node (lf 106115624272048) (lf 15838920812) (lf 106115624272048) (lf 106115624272048)) (lf 8389500973) (lf 918841537910636588)) (node (node (lf 15772000427) (lf 90170356564004) (lf 15772000427) (lf 15772000427)) (lf 130306155323589) (lf 69826975031351) (lf 963864884028997648)) (node (node (lf 4362477615) (lf 1062940781927301158) (lf 4362477615) (lf 4362477615)) (lf 1108007568553853078) (lf 3522845) (lf 7896107269240841109532)))) (node (node (node (node (lf 1204363) (lf 8264925058224903012382) (lf 1204363) (lf 1204363)) (node (lf 12148170899) (lf 1130537658700693552) (lf 12148170899) (lf 12148170899)) (lf 1826971) (lf 3359023)) (node (node (lf 86871016292486) (lf 9298059827641410191404) (lf 86871016292486) (lf 86871016292486)) (node (lf 9224227824150015983770) (lf 12349177868) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7852564549) (lf 107213926793232)) (node (node (lf 999903581552459926) (lf 1135023662786642004) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8412670172895966150788) (lf 108863462883376) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 131407344877742) (lf 954875282128011340)) (node (node (lf 130304812916909) (lf 12349300886) (lf 130304812916909) (lf 130304812916909)) (lf 5436448785) (lf 2056435) (lf 900825483422728208))) (node (node (node (lf 11074183301) (lf 1134993975972691998) (lf 11074183301) (lf 11074183301)) (node (lf 134702322458773) (lf 1130512371275055172) (lf 134702322458773) (lf 134702322458773)) (lf 16980386013) (lf 3408193)) (node (node (lf 12013723795) (lf 900815591442022446) (lf 12013723795) (lf 12013723795)) (node (lf 12685058205) (lf 135249460641806) (lf 12685058205) (lf 12685058205)) (lf 7047274567) (lf 878296495806578716)) (node (node (lf 1026915284114751620) (lf 1130512367516958732) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874309) (lf 135255500439656) (lf 57729796874309) (lf 57729796874309)) (lf 7315726385) (lf 810733698323546128)) (node (node (lf 91277957943850287122169894) (lf 15570526312) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 16309199059) (lf 8523849793) (lf 1135023662652096528))) (node (node (node (lf 335889) (lf 1008911876090232872) (lf 335889) (lf 335889)) (node (lf 135802102669463) (lf 1071965573368102982) (lf 135802102669463) (lf 135802102669463)) (lf 15101321431) (lf 3457359)) (node (node (lf 963857191810515078) (lf 7527172402059630149686) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953575599) (lf 16375775348) (lf 12953575599) (lf 12953575599)) (lf 1908841) (lf 107214061027368)) (node (node (lf 57727112241189) (lf 882790748645785614) (lf 57727112241189) (lf 57727112241189)) (node (lf 127557309112518) (lf 8560181070686570725444) (lf 127557309112518) (lf 127557309112518)) (lf 68727329169461) (lf 98959536488464)) (node (node (lf 8781505959783715651726) (lf 792724804284579878) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1098995421161226388) (lf 3326217) (lf 9297933718055750565916))) (node (node (node (lf 95118293049477) (lf 1008923970718318632) (lf 95118293049477) (lf 95118293049477)) (node (lf 417835) (lf 1108013062084804712) (lf 417835) (lf 417835)) (lf 1876131) (lf 3449251)) (node (node (lf 10478164998020038606860) (lf 1008911878103760960) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1614019) (lf 1062977065475473512) (lf 1614019) (lf 1614019)) (lf 139104127639725) (lf 900815593925050414)) (node (node (lf 1417261) (lf 12349300884) (lf 1417261) (lf 1417261)) (lf 130306960629901) (lf 16577781943) (lf 864786790262095888)) (node (node (lf 3288703017) (lf 1130538757541249062) (lf 3288703017) (lf 3288703017)) (lf 794709) (lf 3473695) (lf 8265060165114212745244)))) (node (node (node (node (lf 1597587) (lf 7379517371482252951582) (lf 1597587) (lf 1597587)) (node (lf 1387141674136125476) (lf 108864000450630) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 1663131) (lf 3522863)) (node (node (lf 783713206178758790) (lf 8265096202707324796972) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362575901) (lf 8707601870102859120652) (lf 4362575901) (lf 4362575901)) (lf 16443580645) (lf 109964249595920)) (node (node (lf 1351843) (lf 130852286586990) (lf 1351843) (lf 1351843)) (node (lf 127008023044231) (lf 135251742343216) (lf 127008023044231) (lf 127008023044231)) (lf 131407344877742) (lf 963886881576763476)) (node (node (lf 6936768500368374268044) (lf 127553751924840) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 6510223437) (lf 114852565098911132447113276) (lf 1135012667535654928))) (node (node (node (lf 1105927) (lf 1008900880973791272) (lf 1105927) (lf 1105927)) (node (lf 9002857885867424645268) (lf 1130531062973005892) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 14832803997) (lf 3293509)) (node (node (lf 117110136348821) (lf 954858786970566702) (lf 117110136348821) (lf 117110136348821)) (node (lf 16980091037) (lf 8781587005880947834894) (lf 16980091037) (lf 16980091037)) (lf 7986798663) (lf 963859940924637212)) (node (node (lf 30239724216359) (lf 1130531059214909452) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047028805) (lf 135256305746036) (lf 7047028805) (lf 7047028805)) (lf 860209) (lf 1134992876326060048)) (node (node (lf 97318524510351) (lf 16375832692) (lf 97318524510351) (lf 97318524510351)) (lf 1744981) (lf 1024097) (lf 117656200593424))) (node (node (node (lf 1006739467) (lf 954873077803057192) (lf 1006739467) (lf 1006739467)) (node (lf 9076653869361651925158) (lf 1062963871671484496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 794705) (lf 3539291)) (node (node (lf 7896026205551422750854) (lf 9298167919530025418806) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819226783) (lf 130854232948846) (lf 12819226783) (lf 12819226783)) (lf 128108541542600) (lf 116559171977256)) (node (node (lf 3288670245) (lf 1044920335231418382) (lf 3288670245) (lf 3288670245)) (node (lf 1679437) (lf 8707908145663846449220) (lf 1679437) (lf 1679437)) (lf 16980549861) (lf 116553870016528)) (node (node (lf 26941189365801) (lf 882796796832153638) (lf 26941189365801) (lf 26941189365801)) (lf 7986667603) (lf 3457297) (lf 7896017197248293535772))) (node (node (node (lf 918828891447050372) (lf 123153758814248) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1548459) (lf 1130537662727225452) (lf 1548459) (lf 1548459)) (lf 1892515) (lf 3441021)) (node (node (lf 990878240020267148) (lf 954873080621727816) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613893) (lf 108862657576996) (lf 1613893) (lf 1613893)) (lf 1135037413930598604) (lf 918833290969448500)) (node (node (lf 90671650296583557193433100) (lf 114359612375120) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 8707854107422429315212) (lf 16577896633) (lf 95665967710224)) (node (node (lf 4362477609) (lf 1130511270421233712) (lf 4362477609) (lf 4362477609)) (lf 778333) (lf 3195173) (lf 954848891365916700))))) (node (node (node (node (node (lf 1204357) (lf 783713199668396062) (lf 1204357) (lf 1204357)) (node (lf 11879694508) (lf 1044931880975925296) (lf 11879694508) (lf 11879694508)) (lf 1810643) (lf 3211559)) (node (node (lf 25840603766799) (lf 7379517379178834346028) (lf 25840603766799) (lf 25840603766799)) (node (lf 1564827) (lf 6493893502061884063756) (lf 1564827) (lf 1564827)) (lf 8929278100447367282850) (lf 3473791)) (node (node (lf 1288063580369010702) (lf 1135017065716875336) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 117111747322053) (lf 12349390886) (lf 117111747322053) (lf 117111747322053)) (lf 1135037413527748780) (lf 963877535526600768)) (node (node (lf 97318390292645) (lf 138004548190316) (lf 97318390292645) (lf 97318390292645)) (lf 7449862215) (lf 16510779576) (lf 1135006070465789968))) (node (node (node (lf 565253) (lf 7896107270340352737310) (lf 565253) (lf 565253)) (node (lf 101716973740197) (lf 138004280049768) (lf 101716973740197) (lf 101716973740197)) (lf 8389369941) (lf 3408183)) (node (node (lf 3288473613) (lf 1135001672554086444) (lf 3288473613) (lf 3288473613)) (node (lf 8389107757) (lf 101165137248270) (lf 8389107757) (lf 8389107757)) (lf 15906676901) (lf 123156241842192)) (node (node (lf 29140078370853) (lf 16845471756) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 114362363281476) (lf 1646665) (lf 1646665)) (lf 909417) (lf 117660831432790)) (node (node (lf 26941189316623) (lf 11007123492) (lf 26941189316623) (lf 26941189316623)) (lf 123709085556937) (lf 1139548160517701820) (lf 109959619084304))) (node (node (node (lf 4765048839) (lf 963865983540641832) (lf 4765048839) (lf 4765048839)) (node (lf 1396180759832092710) (lf 1130537660042870852) (lf 1396180759832092710) (lf 1396180759832092710)) (lf 6510338079) (lf 3342663)) (node (node (lf 954862087049461892) (lf 7379562419573154644020) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228309039) (lf 11141283878) (lf 4228309039) (lf 4228309039)) (lf 15638257831) (lf 900827138461597726)) (node (node (lf 819750800901554310) (lf 1107970729880502284) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128106595147973) (lf 7674638259462424887334) (lf 128106595147973) (lf 128106595147973)) (lf 7852679219) (lf 954849988058529808)) (node (node (lf 105015240155279) (lf 747687708499165220) (lf 105015240155279) (lf 105015240155279)) (lf 134704470319253) (lf 3350935) (lf 1008892084880736284))) (node (node (node (lf 1155085) (lf 1008918473160097832) (lf 1155085) (lf 1155085)) (node (lf 12953526455) (lf 1130538760359821392) (lf 12953526455) (lf 12953526455)) (lf 15101296848) (lf 3178857)) (node (node (lf 1302683) (lf 7896125303430559924288) (lf 1302683) (lf 1302683)) (node (lf 869299194305118384) (lf 13154566212) (lf 869299194305118384) (lf 869299194305118384)) (lf 9224444023324234301610) (lf 10939777064)) (node (node (lf 3154485291) (lf 1107970730014720014) (lf 3154485291) (lf 3154485291)) (lf 114912724082885) (lf 139104664330421) (lf 783720896249823248)) (node (node (lf 26941189333009) (lf 1130517866820010022) (lf 26941189333009) (lf 26941189333009)) (lf 999917328870719638) (lf 3440925) (lf 9298023790048298139676)))) (node (node (node (node (lf 1204359) (lf 86869874638878) (lf 1204359) (lf 1204359)) (node (lf 1466419) (lf 1071953478740197424) (lf 1466419) (lf 1466419)) (lf 1827027) (lf 3440941)) (node (node (lf 96217938911371) (lf 8265006130714777223212) (lf 96217938911371) (lf 96217938911371)) (node (lf 1400987) (lf 10067476492) (lf 1400987) (lf 1400987)) (lf 7852630117) (lf 107212987154448)) (node (node (lf 10551960982613777399822) (lf 1008918475173527628) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7822338331541218279556) (lf 135251071254566) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 909359) (lf 918844288233209928)) (node (node (lf 97318390243469) (lf 90170356580388) (lf 97318390243469) (lf 97318390243469)) (lf 1712209) (lf 1024123) (lf 1008906378532012048))) (node (node (node (lf 10000375941) (lf 963857190132301854) (lf 10000375941) (lf 10000375941)) (node (lf 134702591025317) (lf 138005085356148) (lf 134702591025317) (lf 134702591025317)) (lf 8389369885) (lf 3391803)) (node (node (lf 10134659219) (lf 8265006131814288850990) (lf 10134659219) (lf 10134659219)) (node (lf 12953559197) (lf 114358739402766) (lf 12953559197) (lf 12953559197)) (lf 1892455) (lf 10939777040)) (node (node (lf 125906229502117) (lf 1130500272888872972) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028807) (lf 135253218738246) (lf 7047028807) (lf 7047028807)) (lf 7449747505) (lf 138551552360572)) (node (node (lf 34637770711055) (lf 13154607172) (lf 34637770711055) (lf 34637770711055)) (lf 123159329734856) (lf 115457101795695841518534718) (lf 112158642372624))) (node (node (node (lf 11208417415) (lf 1008905279020367912) (lf 11208417415) (lf 11208417415)) (node (lf 105015777091735) (lf 1130531063107223622) (lf 105015777091735) (lf 105015777091735)) (lf 1040479) (lf 3539277)) (node (node (lf 118208171532435) (lf 9298059832039456702516) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341871) (lf 13959856208) (lf 8523341871) (lf 8523341871)) (lf 16577781959) (lf 89620801896478)) (node (node (lf 8486322024707295297670) (lf 747682759824424974) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114362699792580) (lf 8560226095687728234544) (lf 114362699792580) (lf 114362699792580)) (lf 16309182643) (lf 86869874556944)) (node (node (lf 7010555477762724118670) (lf 1044925283906158628) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1098999269653364932) (lf 3178761) (lf 7822194192156302082076))) (node (node (node (lf 42334217805837) (lf 1008922871206674472) (lf 42334217805837) (lf 42334217805837)) (node (lf 499755) (lf 1130534363923857512) (lf 499755) (lf 499755)) (lf 1925349) (lf 3457393)) (node (node (lf 1279055281468424204) (lf 954868682575216704) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 106115490054320) (lf 15973138542) (lf 106115490054320) (lf 106115490054320)) (lf 7315497005) (lf 954857689941966892)) (node (node (lf 11745452171) (lf 91269868191782) (lf 11745452171) (lf 11745452171)) (lf 114912724033677) (lf 16577880279) (lf 1008900880973791248)) (node (node (lf 3288719377) (lf 1130533259983028262) (lf 3288719377) (lf 3288719377)) (lf 712789) (lf 3359007) (lf 8265042150715703230492)))) (node (node (node (node (lf 1335435) (lf 9297942726354516951070) (lf 1335435) (lf 1335435)) (node (lf 16308953267) (lf 1107982275759226928) (lf 16308953267) (lf 16308953267)) (lf 2056403) (lf 3408175)) (node (node (lf 95667109314694) (lf 8265060173910305767468) (lf 95667109314694) (lf 95667109314694)) (node (lf 1548349) (lf 114358605185036) (lf 1548349) (lf 1548349)) (lf 7852564517) (lf 107214061027344)) (node (node (lf 999903581552459918) (lf 1135024762298269782) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630279) (lf 127555160834096) (lf 1630279) (lf 1630279)) (lf 131407344877742) (lf 1135019269370642508)) (node (node (lf 130304007577741) (lf 16845832342) (lf 130304007577741) (lf 130304007577741)) (lf 794705) (lf 2056427) (lf 918839882200645648))) (node (node (node (lf 13221666949) (lf 783720896249823272) (lf 13221666949) (lf 13221666949)) (node (lf 9002857885867424759972) (lf 936856485035114564) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15101304989) (lf 3547567)) (node (node (lf 7748434236364146507923) (lf 8265060175009817395246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091061) (lf 828753600431046670) (lf 16980091061) (lf 16980091061)) (lf 7047274535) (lf 783715955829489692)) (node (node (lf 1026919682161262724) (lf 936833944040112140) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5436416069) (lf 130857722298476) (lf 5436416069) (lf 5436416069)) (lf 892977) (lf 954848888546885648)) (node (node (lf 91277957943850287122169870) (lf 15838961772) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 14295916691) (lf 1040481) (lf 116556688949264))) (node (node (node (lf 598033) (lf 1135012667535654952) (lf 598033) (lf 598033)) (node (lf 135801968418967) (lf 1130534361642156102) (lf 135801968418967) (lf 135801968418967)) (lf 15101321375) (lf 3539279)) (node (node (lf 963870386419851410) (lf 8265042165009354391606) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953575583) (lf 16509993078) (lf 12953575583) (lf 12953575583)) (lf 13282128667113555558440) (lf 107215269134376)) (node (node (lf 3288670247) (lf 1130511268139532302) (lf 3288670247) (lf 3288670247)) (node (lf 127557309112516) (lf 8707755023276515573828) (lf 127557309112516) (lf 127557309112516)) (lf 13724936101521842143284) (lf 100059182333968)) (node (node (lf 8781505959783715618958) (lf 1130500274633703462) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1098999269653250196) (lf 3195149) (lf 774704906270769180))) (node (node (node (lf 112711552966797) (lf 1135024762163740712) (lf 112711552966797) (lf 112711552966797)) (node (lf 94905178124558540946620442) (lf 1130538761970434152) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1925351) (lf 3187075)) (node (node (lf 103914386137229) (lf 1135012667670364224) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630403) (lf 91270471270436) (lf 1630403) (lf 1630403)) (lf 139104127590605) (lf 1135002774548742190)) (node (node (lf 26941055082509) (lf 16845832340) (lf 26941055082509) (lf 26941055082509)) (lf 8707854109071898132676) (lf 16577650871) (lf 963865983540641808)) (node (node (lf 35737416605713) (lf 101166882185264) (lf 35737416605713) (lf 35737416605713)) (lf 696393) (lf 3490079) (lf 9298077833243826683932)))) (node (node (node (node (lf 7158066364012550996100) (lf 8264961087021922041886) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11363716799950764785700) (lf 138001998348358) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 9224371956932425629850) (lf 3391797)) (node (node (lf 1140973581) (lf 954857687458938924) (lf 1140973581) (lf 1140973581)) (node (lf 4094074925) (lf 7674638245168773726220) (lf 4094074925) (lf 4094074925)) (lf 15638241477) (lf 112163272884240)) (node (node (lf 1368227) (lf 698136016963354636) (lf 1368227) (lf 1368227)) (node (lf 1035945575462789314) (lf 13960151120) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 7449976937) (lf 1008922877850550356)) (node (node (lf 8707709976289488486564) (lf 138004279771240) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 53331750395921) (lf 139104664527069) (lf 105561572507664))) (node (node (node (lf 122887) (lf 1135001672419213352) (lf 122887) (lf 122887)) (node (lf 1499191) (lf 1062957274601717828) (lf 1499191) (lf 1499191)) (lf 16980353229) (lf 3342661)) (node (node (lf 117110136283269) (lf 963865986225324078) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362592311) (lf 9076870019049658892302) (lf 4362592311) (lf 4362592311)) (lf 6912794663) (lf 1134996726765027356)) (node (node (lf 88858040197222780681601030) (lf 1062934733606715404) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 663625) (lf 882806693040783396) (lf 663625) (lf 663625)) (lf 7047094321) (lf 85770362912784)) (node (node (lf 131403519221931) (lf 16509747227) (lf 131403519221931) (lf 131403519221931)) (lf 7852433491) (lf 1024065) (lf 1135030259721961488))) (node (node (node (lf 9597722763) (lf 1008916274136809512) (lf 9597722763) (lf 9597722763)) (node (lf 9076653869361651925142) (lf 1130533262801600592) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 123709958095056) (lf 3318163)) (node (node (lf 1269787) (lf 1008906380545622070) (lf 1269787) (lf 1269787)) (node (lf 1441187619047702576) (lf 1062958373643583558) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7449976939) (lf 116561319460904)) (node (node (lf 57727649128485) (lf 1130531059349127182) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928820162629) (lf 8560226107782356140102) (lf 59928820162629) (lf 59928820162629)) (lf 16980549845) (lf 117653515862032)) (node (node (lf 35737416622125) (lf 1130511269750145062) (lf 35737416622125) (lf 35737416622125)) (lf 7986667591) (lf 3490065) (lf 7379517370382741323804))) (node (node (node (lf 918828892453707914) (lf 138546921832488) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1548443) (lf 1130537662861443182) (lf 1548443) (lf 1548443)) (lf 1990891) (lf 3506557)) (node (node (lf 990895282651873428) (lf 9298122893429356281928) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 46734412128261) (lf 114360215797796) (lf 46734412128261) (lf 46734412128261)) (lf 1135037413930598572) (lf 954862087988478004)) (node (node (lf 90673421238059478307651620) (lf 138002669142096) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 7449747527) (lf 16577798329) (lf 819754091852234768)) (node (node (lf 3288670225) (lf 891809493645049904) (lf 3288670225) (lf 3288670225)) (lf 761931) (lf 3260709) (lf 963856090620674076))))) (node (node (node (node (node (lf 1335429) (lf 954849988058611742) (lf 1335429) (lf 1335429)) (node (lf 105564995961004) (lf 1130531061630828592) (lf 105564995961004) (lf 105564995961004)) (lf 1810635) (lf 3309863)) (node (node (lf 2080514063) (lf 8264961094718503436332) (lf 2080514063) (lf 2080514063)) (node (lf 2056383) (lf 7674485122781442850828) (lf 2056383) (lf 2056383)) (lf 7852597349) (lf 3506559)) (node (node (lf 1288081172555055118) (lf 8265096220299510841420) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 125908377215173) (lf 108862791794726) (lf 125908377215173) (lf 125908377215173)) (lf 1957999) (lf 1135012670153392192)) (node (node (lf 130304007577771) (lf 130852286791790) (lf 130304007577771) (lf 130304007577771)) (lf 7449665551) (lf 135256306679992) (lf 98964502642704))) (node (node (node (lf 2483134469) (lf 9298059819944828796958) (lf 2483134469) (lf 2483134469)) (node (lf 134702322573461) (lf 138004548485228) (lf 134702322573461) (lf 134702322573461)) (lf 6241820701) (lf 3424567)) (node (node (lf 5435957261) (lf 7379517380278345973806) (lf 5435957261) (lf 5435957261)) (node (lf 8389107741) (lf 91268994875406) (lf 8389107741) (lf 8389107741)) (lf 16443547845) (lf 123158389325840)) (node (node (lf 88255274378863047984037892) (lf 738675560435449868) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4899528773) (lf 135253084520516) (lf 4899528773) (lf 4899528773)) (lf 7449944145) (lf 1135030262339436640)) (node (node (lf 61026184060967) (lf 11141341222) (lf 61026184060967) (lf 61026184060967)) (lf 14027423944) (lf 9335178535360133824700) (lf 954875276826345488))) (node (node (node (lf 10134610055) (lf 1008901980485435432) (lf 10134610055) (lf 10134610055)) (node (lf 101717107957927) (lf 936857584546742342) (lf 101717107957927) (lf 101717107957927)) (lf 778327) (lf 3375437)) (node (node (lf 7822230220957683957892) (lf 7896071253637961613364) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228309023) (lf 11812372528) (lf 4228309023) (lf 4228309023)) (lf 16577847527) (lf 954852741804097566)) (node (node (lf 1035927981531652258) (lf 85222084427790) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128107132035271) (lf 1071957877524906022) (lf 128107132035271) (lf 128107132035271)) (lf 16577896691) (lf 963857187447488528)) (node (node (lf 131404458762415) (lf 792723704772952100) (lf 131404458762415) (lf 131404458762415)) (lf 134705007206597) (lf 3482023) (lf 1134992876326158364))) (node (node (node (lf 24740957921293) (lf 1135019264605519912) (lf 24740957921293) (lf 24740957921293)) (node (lf 12953526453) (lf 1062977065811017832) (lf 12953526453) (lf 12953526453)) (lf 843877) (lf 3211625)) (node (node (lf 1269907) (lf 8265060184905422045248) (lf 1269907) (lf 1269907)) (node (lf 106115624304824) (lf 13288783942) (lf 106115624304824) (lf 106115624304824)) (lf 1941613) (lf 13087260712)) (node (node (lf 11745468587) (lf 10403102868) (lf 11745468587) (lf 11745468587)) (lf 114912724082829) (lf 9298262528114529304756) (lf 864785690750451728)) (node (node (lf 3288719401) (lf 1044926383417786406) (lf 3288719401) (lf 3288719401)) (lf 1108007568553951382) (lf 3473693) (lf 864776898818342940)))) (node (node (node (node (lf 1335431) (lf 7379472335485979164702) (lf 1335431) (lf 1335431)) (node (lf 3691421747) (lf 1130534360165761072) (lf 3691421747) (lf 3691421747)) (lf 1827019) (lf 3457325)) (node (node (lf 96217938911367) (lf 864785694911365164) (lf 96217938911367) (lf 96217938911367)) (node (lf 2056363) (lf 1062931984827645964) (lf 2056363) (lf 2056363)) (lf 7315693637) (lf 10939072528)) (node (node (lf 122606218043535) (lf 1135019264740130892) (lf 122606218043535) (lf 122606218043535)) (node (lf 8412634141899923931268) (lf 12349472816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8523735087) (lf 1135017070347386952)) (node (node (lf 130304007577765) (lf 91269868208166) (lf 130304007577765) (lf 130304007577765)) (lf 6510223437) (lf 1040507) (lf 1135007169977434128))) (node (node (node (lf 11074117765) (lf 9298167906335885885470) (lf 11074117765) (lf 11074117765)) (node (lf 134702591025301) (lf 138005219573878) (lf 134702591025301) (lf 134702591025301)) (lf 15101305045) (lf 3473723)) (node (node (lf 12013707411) (lf 864786794422992942) (lf 12013707411) (lf 12013707411)) (node (lf 16980123837) (lf 127552879132686) (lf 16980123837) (lf 16980123837)) (lf 7449944167) (lf 13087260688)) (node (node (lf 810742502000967812) (lf 101165472776204) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 598087) (lf 130855843250256) (lf 598087) (lf 598087)) (lf 893033) (lf 711654505045000208)) (node (node (lf 61027123585063) (lf 13288824902) (lf 61027123585063) (lf 61027123585063)) (lf 5839167571) (lf 1040509) (lf 963886874261880848))) (node (node (node (lf 13355901063) (lf 1008906378532012072) (lf 13355901063) (lf 13355901063)) (node (lf 101717107859607) (lf 1062958374113345606) (lf 101717107859607) (lf 101717107859607)) (lf 778271) (lf 3359055)) (node (node (lf 100615985488007) (lf 900818889976905780) (lf 100615985488007) (lf 100615985488007)) (node (lf 8523341855) (lf 15838904428) (lf 8523341855) (lf 8523341855)) (lf 16577781927) (lf 107212987940894)) (node (node (lf 26940786663461) (lf 792718756098211854) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044949476249747652) (lf 1062957276547874884) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 9224480056519836713138) (lf 94560953106448)) (node (node (lf 8781505959783715651750) (lf 1062939682415673380) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 990909030104334484) (lf 3211529) (lf 7895981168451274506268))) (node (node (node (lf 81000834017446539126980612) (lf 1135023662652096552) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 516147) (lf 1099005862830047336) (lf 516147) (lf 516147)) (lf 1990885) (lf 3482023)) (node (node (lf 1279072873654468620) (lf 963875881829974080) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 565315) (lf 16510009462) (lf 565315) (lf 565315)) (lf 68726792233005) (lf 1135001675037114412)) (node (node (lf 15772016811) (lf 96767426330672) (lf 15772016811) (lf 15772016811)) (lf 130306155323533) (lf 16577880247) (lf 1135001672419213328)) (node (node (lf 35737416605737) (lf 1071947981182058534) (lf 35737416605737) (lf 35737416605737)) (lf 794711) (lf 3408159) (lf 9298059818845317169180)))) (node (node (node (node (lf 1597579) (lf 783713205037154334) (lf 1597579) (lf 1597579)) (node (lf 8929043885775664726162) (lf 1130538758212337712) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1728667) (lf 3457327)) (node (node (lf 95668115988618) (lf 9298077842039919706156) (lf 95668115988618) (lf 95668115988618)) (node (lf 4362575925) (lf 130851279847436) (lf 4362575925) (lf 4362575925)) (lf 6778560549) (lf 98966985670672)) (node (node (lf 303139) (lf 1135030259856408672) (lf 303139) (lf 303139)) (node (lf 98531217821732469624815622) (lf 130853695766576) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040935598) (lf 112161125810252)) (node (node (lf 103915460010125) (lf 108862054252614) (lf 103915460010125) (lf 103915460010125)) (lf 6510223377) (lf 2072701) (lf 963875879145439248))) (node (node (node (lf 13221798021) (lf 864785690750451752) (lf 13221798021) (lf 13221798021)) (node (lf 9002857885867424759956) (lf 1130517868833275972) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14832804045) (lf 3178821)) (node (node (lf 99516339626131) (lf 918829989951537198) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992669) (lf 7674638246268285353998) (lf 12684992669) (lf 12684992669)) (lf 7449927751) (lf 918841536836894748)) (node (node (lf 8412526040113556504708) (lf 1130517865075179532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028805) (lf 135255768875116) (lf 7047028805) (lf 7047028805)) (lf 7315529777) (lf 963856087935844368)) (node (node (lf 91277957943850287122137102) (lf 15973179502) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 14430134419) (lf 1040449) (lf 1008923970718318608))) (node (node (node (lf 598057) (lf 105561572507688) (lf 598057) (lf 598057)) (node (lf 135801968320663) (lf 1044949473161969744) (lf 135801968320663) (lf 135801968320663)) (lf 14967038111) (lf 3211609)) (node (node (lf 963870385950048390) (lf 9298059833138968330294) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819292335) (lf 1062939681945911332) (lf 12819292335) (lf 12819292335)) (lf 15638257865) (lf 109962102112296)) (node (node (lf 57727649128487) (lf 891797947900542990) (lf 57727649128487) (lf 57727649128487)) (node (lf 630859) (lf 8560226106682844512324) (lf 630859) (lf 630859)) (lf 16980549875) (lf 105557411561488)) (node (node (lf 8781505959233624260750) (lf 101166211096614) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1761367) (lf 3375377) (lf 8264925057125391384604))) (node (node (node (lf 774704907278172292) (lf 117656200593448) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1564861) (lf 1071986464089030764) (lf 1564861) (lf 1564861)) (lf 1990887) (lf 3219847)) (node (node (lf 121506572181645) (lf 8265096218100487585864) (lf 121506572181645) (lf 121506572181645)) (node (lf 1663171) (lf 96768029491236) (lf 1663171) (lf 1663171)) (lf 139104127590573) (lf 95668451393582)) (node (node (lf 59926672416805) (lf 107762542608452) (lf 59926672416805) (lf 59926672416805)) (lf 8117504253868195217548) (lf 1112522164304265398) (lf 1008901980485435408)) (node (node (lf 3288702993) (lf 138001058758704) (lf 3288702993) (lf 3288702993)) (lf 794697) (lf 3522847) (lf 918820094346887196)))) (node (node (node (node (lf 1089541) (lf 7896071241543333707806) (lf 1089541) (lf 1089541)) (node (lf 1387172460931489842) (lf 114361558589520) (lf 1387172460931489842) (lf 1387172460931489842)) (lf 1810525) (lf 3424565)) (node (node (lf 26939175854093) (lf 963864886713696300) (lf 26939175854093) (lf 26939175854093)) (node (lf 4094074909) (lf 1071938084704993294) (lf 4094074909) (lf 4094074909)) (lf 15638241445) (lf 116559171977232)) (node (node (lf 1400995) (lf 85222084411404) (lf 1400995) (lf 1400995)) (node (lf 963880284776317062) (lf 15973417070) (lf 963880284776317062) (lf 963880284776317062)) (lf 909421) (lf 1135023665269669972)) (node (node (lf 8707709976289488486540) (lf 138004548206700) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 5436448785) (lf 1139548161054703836) (lf 918844280247222288))) (node (node (node (lf 319495) (lf 94566456066088) (lf 319495) (lf 319495)) (node (lf 1396149973036711974) (lf 1130533261996294212) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 14832738461) (lf 3162439)) (node (node (lf 810733704834072708) (lf 9298167915131978907694) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362592303) (lf 1228948) (lf 4362592303) (lf 4362592303)) (lf 16040927463) (lf 89620667678748)) (node (node (lf 88859811084653856798556166) (lf 1071941932861472780) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047094345) (lf 1062950678135930916) (lf 7047094345) (lf 7047094345)) (lf 663601) (lf 86864103194640)) (node (node (lf 105015240155303) (lf 16510050422) (lf 105015240155303) (lf 105015240155303)) (lf 7852433477) (lf 8389402689) (lf 123153758814224))) (node (node (node (lf 13624254603) (lf 1135017065582231592) (lf 13624254603) (lf 13624254603)) (node (lf 9076653868811560468630) (lf 1071971070926241872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101313244) (lf 3514795)) (node (node (lf 237595) (lf 7527172407557188288576) (lf 237595) (lf 237595)) (node (lf 106115691389105) (lf 11007082532) (lf 106115691389105) (lf 106115691389105)) (lf 16040960235) (lf 117660831105064)) (node (node (lf 7046766629) (lf 1062934733740933134) (lf 7046766629) (lf 7046766629)) (node (lf 44535388872717) (lf 8707908146763358076998) (lf 44535388872717) (lf 44535388872717)) (lf 16980549813) (lf 123151745089552)) (node (node (lf 26941189365777) (lf 891803996086911014) (lf 26941189365777) (lf 26941189365777)) (lf 118211661586583) (lf 3522833) (lf 7379562406379015110684))) (node (node (node (lf 7527046286980775231620) (lf 7084333445201925619756) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 2056381) (lf 1130538762373087342) (lf 2056381) (lf 2056381)) (lf 1925315) (lf 3359103)) (node (node (lf 990895282651873420) (lf 963880279876485192) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 97926681079912863791333380) (lf 127554355527716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1067481769849749676) (lf 963869287243235380)) (node (node (lf 90673421184014633310388236) (lf 127553751908456) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 5436399631) (lf 16443580601) (lf 954862082686615568)) (node (node (lf 4362477585) (lf 1130512369932877872) (lf 4362477585) (lf 4362477585)) (lf 778315) (lf 3309861) (lf 9298167905236374257692))))))
set_option maxRecDepth 524288 in
private def p18523 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30d62648278984b01146124c2d865e30d211dc2f50475049e248812681931644064410b889e042a5e8c2f317a12dfe1698b7e979b0bcc5e643c7809a0f1a5e5c4c517952d9e0718b66816b039c05a454f8b26153a0b8c11f02e1051e08e814686b30bdc1ac40f981c603e207dc0e301f504060718100826f046c09b4135823604d2098c11b026104ce08d8132861b0bcc186431385e60c4a272c59509c9168e2c885a28b4316442d0459f8b22167a10bc121042d0ee617c83b8825f046c097411181ca04422d3c5910b4d0c3e179830e86170bcc1854251809a0942611c04d1845018608f80609837012461d414d80a205325dac2f317692dde21e8b7697cb0db41874bbf87620f8a5d4c0ad18350c8e17a832296e313245d74141896605045df8c0e830f128c0c3463f85ae2dc2304c4cb0a21180e31886088283046417886030c7e050418b823d07ae035a123c2470525095e5f284d484a3047412b8ba88297047412884cf028d052608e814b0292091c0dc45e3823a30b21e4c5e305b90f0e1e483c286030bbc18044e182320502030c4e100c1312604e80588b6704742d94c178232305a2d9c24f0b65311e25a8c20988b121c6074c2d899e30b2621c4c3064a2eba620c43707a130fe25f84da8c571a043158274984304640aa8c20987b126461743d5823a16ca1e9c3d3080a0f52188c2f30621061e1798031030d30ee0e08bc49873068c04a4c3785ea12640188345030f0dc418740618376061c0308170986b010425d4663868a136a234c6770cc611a2619c11d02950c8e2ba83229863004c03f4c2f89be13fa616c251029530ae1778025060130a62ee85ee97cf05bc149463997ce18e2063c0f5018d309e01283ea984b046425e8140984713141e34c21834a04fa60fc1a3013512ee17884bb07ba0c5a60ec66909a9306e11780c4983306541b8807a8323064407a8c0a982f069c09f43eb85de124c1df830087d30fa420683ea975701445d54b9587620f9a30dc2f30c35174632e85d08b7f068c04c4321800a0004068431d8002034a13cc2f5063908ee0258320847308ec13c82388b7310bc229845c8b6701445ca40d981b216fc2dc887c81b321e42d9887a81ab036400680d4982b02b405f4505885e1172280c50508da1402307c66f0c1d304e07d80ad0cc1304640085af0ffd303e25984d487870f0c20e4c0d89be144a605c05d00ed302605680d295770e64044850d1575301e16a82e6980b01ac3f94127822e009c0bc8126980702b40624c0180ba02525ffc05d01212ff602e807a97ab0b4c5ea446585e610bc218831288c7119420184628d07090434186278ce6189a07fc0e301fd2fee169851297f303a4071807897ef01740494bf585a60b8a5f9c00f090919c61788045062d19ae335867097e308441494bef84fa0a340cd4bed806a03025f5c11d099612125a4c03f00822d225f4c5170b9917ee02c85fb17cf19dc2e74be58a2e199233ac0590c7e19d42e64be3801a004c04942ff85de0bfa58ac6750c7d055e58181571616053c57f415782ba055c57a4b0395ee2c540a98b0297c3102c20d837697bf045c093433385de122419982fe97bb122419b84d48acb15942d14081815a030203ec07d000602025edc39d01552f6621b830506ed2f5e07082c70211042e07082cb0116042a089c0e502252f560b3820103a52f4e2d788308b4b0bb447985af11e10bb62db85bd122d032621e85a48187030c00280c885d70bb413b82ea97a300d418643678026003422b809280bf017c1b3807a979f013c5e74b7f84022dfa5e7c2f507c213341914bcd893a0c2a5e5c49f09b52f262458126978f04740a443c7823a093c0a543c187820f1c20e4bc5823a13140a44bc380ce20fa5e0c21104b52efe33a8664977b02b406b4145823a05125ddc2f3023600dc00e4bb9876210725dbc3450c01258e4b1896108392ed62558037061d18ee32e863a8caf195c5d9c6770bf52ec61a3860189862eba2e2c0af052506fe2e28600837306fc0dc8292863f0bd418f4baf85ea0c825d5c2f517551a162e385f28ca71a143294bad89be14425d5c4d106412ea6267814a974f02b40684ba5874a11725b3c43516cd2e8e21b83ce974313345cfc2f506452e7617a84d10645053608e84d102992e6e15782e89727038c5c9464f8d02193a5ccc5910b492e5e33b8638972b13440a545c78b8e194a5c4c0e317112e4e15680fe972318ec32e85fe96d310fc5b44b8f8c3e19cc2f24b8988822e225c6c4d50c7219dc3334b8b81ca03a40494b89857603fa5c3c4df09f919ee30f86730cf52e162638510970711dc23e851097030b3c40d466d8b8e19b25bfc2ab05c5097e12f8b7d8512075a5bdc11f02420a4a5bcc6030cea18da5bbc591057213e42d34b758b8e176c05545e38c66177633c85e28b9317242ee461d8cf218725b9c4eb03012dc6108816705620a4a5b7c0df085a03c2330c0ff01f60acc062461b894e0c4228cc5f90a2f19d430140998a2e11d428c4097812e002c04c45cb8b96186a2e1c5c30cc211a2342c66f0d09185e33786168c271a043094b6d815a007208ac0e50229197e1d883d08bdb1a042f645f58cbe17d233fc6810cfd2dae15482e296d3038c03a8b67856e03fa2f4c5c90bd12d9605585e30cf2176207ec0e301f92d8e272828d0839) (ReplayFast.packedGroup 6 0xa2c20b85e31a72153a374c24f06411ade04d896283531adc0d481a513dd1ade20d84130816105c4a681a712c51a4e07480e50135054e13e828d033e106c073840b01d21a4c504892b0d6e271c0bc86e906f20dec179801d023a274c23d84730da2054c6458a048dd3271c0bc80e701d21ba41b089f905e6007408e89d302a21b4235bc92b141209f4146819f0836039c071840b01d2046c5dd801d06f627e41b086eb0d6e019c34e4c1f81ce03a460f4c4797d2016260fc133023611c400e46e981ce03a437486eb00391ace0ad815513891a4e29a827d051a067c34980e701d224f44f586b3003a046c4e78175029e1b42359c27d051a067c34989eb127a03a407282f305ea28f45278029097a011460f89cf02ea125c0a78bdf0d6617e260fc47102651ace28b8c47027e307c4af46938836039c20580e9023a0074179847106f614d449e86930266273a349c0e302ea1bac35980690d25159621c82b50ac934e6116813098e701b407940638876018c02e841d04fe03fa05ec0bd18e510865c4802d1a5508ce11982208307108469b417f830609b40bf4d378546019c0794d31887615746984d35886a117a683c4411a0d34ae2208d2a9a671104698c2bb0b450886254813683ab09cc11041d183aa0a0c0e84d2f8b7a2412696c43519a134ae15d80fc9a5316dc46c4d2785762e241b780c8836b143c0da4d258b6e2412691c4331731133e26781469a43139c68fc2af1731347602481449203240448285bb1205346e25281328b9706d42e5838a9a3307641744ba7849e01345d3454b8a9632f230cc6190369345e13382e69a2b0a741078125043634140c14d13894a04c230cc5f50c3134461568ce28cf719ec10e4d0f885e3342686c5af104d342e21c82af19ad34260b281e10301341e15d8b989a0b187c3064d0386ae0d8a680c2ab19e533fe15c84330b4533f62d788e299f7189c2f84cf98996051a67bc04903a533d6252813499e72e242208195173124062da890099ab0aac1008cd487cb0ec41f24cf188663342677c357071533b61d38462920316bc4804ceb8d0a0e2a5c1c4c7170533a61688ce784ca0b8a671c2d119c5339616882af19c7099417344cd899a09e2329c6530711338633d821e99bf0ec41e64cdd87fe0d8a329c6530b59336e05d80fc99b3157c2d14cd78aba168a66ac2d305d1334e21a8c4499a3114c22f4ccf885e117a2e5c5cb0ca92dce01a8b7296d70b441308b6a999b09941754ccb886a2e4a664c43501fd331e027831e97b701ac04281df021a2f6c662c5db0be5330e24b8c7896db011c5b640b181620072660c4bd027d32fe63c80a50bf532f6057821684eb122c01185cf0b9a2ecc28b81170252309414e816504e932ee01180a50bf632aa13ac4b5007e309413a84e08c2b18540da4275841e0b140da861704e932e6016807a996f012c5b8462f8b8e18ba33bc0490ced32d625a84d48c170ab417341ad8916008c25a803d0b9e17345d98517022e04a431a8c2509c2083c14e81ab035a18ac3058180996712a40984663893a198a650c4ab194132c62e88058992f00cc64b4caf88ae04522a4c549042d031e01680c6995b00cc2548233026932ae2458c78995312ac01b8312994f12bc26a4c49804200f46244ca5815a08ac0624ca3845a04d2650c037062130762e88c1c993f0d0c32d4c9d89120c0264dc49d0692196a30dc0350c35196e018865a86030c0417f8423075e32661b1864b0c5d31ee24e8c7a982f12e460b4c97893e32561158134992712e43184c91809e1802647c35b191b125c17f4c8189863202642c4b9004202746424c13892e304a645c34909b53226108825c990f12e401f80a3190b06c402c8c8397d204fa640c347047531fe26184da98fb0d1c26d4c7b868a0c3a63cc02702ea2f7a63bc4a9026931d624f813288bb103422e4c738ac60f4a638c49717be2e441804c6f895604d2636c4ab026531ae0c6813298730d6c1d34c25896a056409f40b98a2e30e46128013017130e625e80450a2e30e409f4677839619da634c667172e0e4c1994c678aae1212632c16f09090f2e1e5831298c711d427d4c61855a0aa460a4c5f85aa0ba262ec5630799316e25f8c0c97072e0c2bb4c598866167a124c24901ad315e16982e698ab13245cf4c53885e0f3a628c42f0839313e24484d4989b2e5c3338bdc817308f406b40b5817202d2625c48709a9311e0d2813e988b0ab407e4c3b85aa044230dc3cb0c35308626284da84bf0b5c12f4c1386be0bfa5f2c49909b52f2602181a5096a04fa2a3c58b0a8e16225b9c4a3061d2d8e22a81148d0310341e84679838619de2658bc68ce7038c609466181c61982337c59516c519761528b728cb70bcc5f24659865a311231ac03d188d18c601f8c20822f045c5e445658b221592078c0df01e1041607081048b3716342cd412b822e04aa094c117025103ce06f80f281db037c07640ef81be03ba181c2ef06050436070810c82130384084410781c2041a09ec11902790c5e1788316827f046409f45ad8b1e16b22fbc6350bed17ae31a85ea8bbf18d42ef45d38c62174a321c65d0c85192e337864a8bb719bc2ed461f8ce6187a316c6790c59192633c86488c471a0431145d58cee1752200c65b080118be32c840084eb18bc13a462d8c5a09d223ec47d09f9)) (q (ReplayFast.packedGroup 6 0x36606c885294e7280452f8c1713c529be506815513dd299e502833113f9296e4a18a57870228261bf8a529287106c209840b082e25644b1837d12ad24d60078011097e24d2498c4c91819097626f84cb050a0a2c24c8a4f17d615bc12e470d94b626a235bc069010e2472349c529127d05d649c8175139908ce1198930896f13145f24329851a0a14349423382ea272a02dc37f12a500e6146828501d2039411983290cc6291c01c8a5f00b6073c04d838712b1016e4d4823314120ca402d84c500720a341428a73178d00e601c84df13522824119832900b612fc28a828d050a12dc2a7cb8b039912de01c89a9141208cc194805b051a09f425b854f033512de26f8499187a13f425b8be08a9f03a4073854e8cc714fc4d445d588360a3420982850816105c07480e5039e1ada2a7cbbb069a2f2a25bc2f304fa102c5a48bea869f27445148c97130d0cae61189a080b7106c073840b01d224e452b8a4b06560e4402d8175069d016e49c8a571496299c1c8832b0836039c20580e900b60d3e4e6811b17760ddc1a7870d1286007202dc39100820cac010815b00b2173c2ea805b1716256a194c9a9046628242a78a57127203a407382f5096e047400e801f0cc628e419489cd128700cc4bf4329866a29bc19446639412153c07480e705ea12dc08e801d006a25fa2a7c4b7046600e44a1849905ea137c5f584d10836102c145841707aa198c2b783770a9e155c27d4a4f823a24d24d5c339067a28d24a1c9a9046614fc2958a5e926b1264145841709be12142bf857d0a9d12de25b89a9126a055435989d7192e25b249ac9a90466299c25b84c30072126417a841b051a09f42058a4f125200fc49a89ab06ee262c49880590b9e17345cb8517182e24fc26f84ff09f6066c08d83eb090a155c4a14b7180b22fa460b4935949e08cc19e8934949f12dc62189a90466299c25b84c30072126417a841b051a09f420589ab06ee293c26f84ff09f6066c08d84851693155c2d14a4f80420bd407380e9149e046c00e8033169200fc02c85cd0a2e305c4c34b49949e03a407382f502360074019896c949f008452789e313b627146618a6f9722304a527c021007e01642e785cd1766145c60b89d1198629024d5cbb7096d1bae2618662896f08cc50489a9051a039c13e80e91272295c4f380a502aa12dc51c8bbb033627340ba874e896f00fc0aa80a500420d7c19a80590b9e17345cb851705fe119c318813f17ba256a119ca09096e26a4119852b14d512de4d484b7149e0a34119828503a603a4073827d14de066c5dd898b0836104c2058417135612b426284c3035226ec0aa86eb109214244b149ab935626a425b8a4f051a08cc14281d301d2039c13e8a6f03362eec4c5811b0072126463e8bc71692007401989bb02aa00fc02c85cd0a2e261c6498946969306a43698155137727bc4ef89af870e25324d5c0e901ce09f41468a6f03362eec01c8499064a31fc6a244b784fa0a34537819b04660a1425b832517961a4e0e78692931700840128930896f03a4073827d051a29bc0cd8bbb046626b425b8641172e26ac2bf8c27137512de4db8c81135e12dc07380e513d60f5c069898a94df26a452d8233051a0a145378a739716074a537c23313521a4c537876503e61d42537cbc50351249e0ad89c88dd700f431886070ba22ec46a28058846700e426f8d490465124e0118021124d0ca60ad8cc2846700e45398a11141226a449c8a39004202943758233139a330c24b85ff0ba20ca465f8c49007e256c69e89e686530c941948b71149508ce3758d47046612b426484cb1692279c02c85cd17162e12119c4df1a9a08cc01e8d3d12b508ce2528c2f06b61bac5088a3900b2173c5cb82ff092629bc4bf803304652e1628b863112b51bae26f815502b6279c4e68a23023a132c2528c1f0dd600242424a73807228244d4828d04fa066c6a5893914e605544f38a2309960f1c4cd4a7389be351c0528021170a137c53986751496354e26485108ceb010433a8c2c9aa30f5c4f54d4f89be35226a6c28d050a03a40728515012607326a5c4bf175a00e26a4c4bf0a211b761df86dc9a8f03a40738bbb064a2dc46a2c339065e28c26a1c529148132ae2948a529423128c5084bdd83461a4a53bc53d0a52297a533c0a9014a24d252dc0a51245293e05080a5123905760ae8caa947b00d460a4a1186d630ba504c53b135127ae0208316939f137c5f5498389662f724afc2f305ea0d4249ec24f01b616cc1f141538946054a29ac47509fd0c0e244848b13f200dc4e3415386d60c3a04fc94f070e2832037c9fd06fa280201cc15300de00e44fc803512dd00e6037892b1412054c01c8179013e271a01cc06f02a600e404fc03312dd00e6205841b05f60dec037892b14120d840a9801f04fa0a340cf89c7007227d404f822f0b4e28442cc8896813f0d84072848f01c6030c1dd83030c7a06fc093815113a62e9c4c8406f8a6a054c0378a3d003e24f404f89cf0066260a04fc0a502b6330c2ff85d112be299c04f8a4f00820ca402c495f82b6330c2ff85d1014a0cec62480590a52257c01f8a770d26072c4f5409f82b6330c2ff863b0ba2310c6248c1312be320452d406f806a260a02dc05b013e01ba6a0c32f067a291a69fc2ff0c72016269ec0e901ca34ee0e5809a8dd7) (ReplayFast.packedGroup 6 0x2bf20d6c35b096e131a08bc9b5013600040168117035a0d6c1198b97096e14f42634117805e00b4000809b02e608cc5d98117134908ce11985cf00b202845c58946846703a40728041007e00f44ef8d3b12ad06b6071807c813f026c4da80e301d227f4020809f035a01642e785d1172e2ecc3348233060201fc1818c0e86030d6c1b7837114020ccc4fc4233813626d40b98199022e271a0d6c0e301d2175204fc041136a038c07485d5013626d407180e9013e01e4651807706b60dc45008173033227e419989c70c7a03760df8116813f12cc48c8065013603740718031005e0c0c4fc89c7013e01f40b981170bf217fc58a863b062e0bfc1ab84470726327204fc9b506de0e64500406f82ea26d404f81ad13fa2834020806f003e08ca037ca0d194601ba119c4b31232019404d89b501ba038c018802f13f2271c1be8a0106de01f40b981170bf217fc58a863b062e0e141c18c9c835b26d420d84130816105c05080a90a52258c52f82331945027e0ba809f065632ac032809b136a037407180e9008212cc02c85cf0b9a2e5c5d98b15062e14a448d8693060229040d68371022e05cc03f4301888e122429e830105fd1a4e48d844700ca0374018802f148227442448c8d0a7a0c061ab83008c632fe4263c36f06e228d2195c9b5003e00940118529035b038c0748a41098e274204fc1ad0656027a2eac01f0ba90cae0248b8a835b0a3414281cf035a27f450683870656253a2eac025004627e44e384c786e20cc60cc807e8657039404b423380022e2a0d6c233007e05d4032809b01ba14a448d832b0002007c017805913a206b42ea432b936a328c53b42338dd2274a0bac039065601241988175124e274a0bac09b00720cac0248331136a05d411984c70c620084349892a8c6300e401d870d013601642e68517184a14342f1c039008e2682263c03900761c34502893913ce29ac0108b70866305d44da84c7046708cc19783311495131e1958039008e05d44cb870d007200ec1958049008e266c263853b1255131e4da84df0136008402c85cd0a2e263c61281a3098e19d44d1432b82ea0cac525853b13f90cc619f8a47064a0cec0a38a30865705d419583310072013429d8990866312cc1988039007626d41468285039a178c010892b123a24a431a83870c0e24fc32184df062e131c1ee89448bc70a1414681cd00720cc401d870d013626d420d84130816105c02c85cd0a2e178c4a7894d182e258c26f8675098e25922f1c331007200ec386809b00b2173428b8285051a07344da83870bc6283426f84c70cea28522f1c09b179202644dd44b789120bfa195c03900761c3404d8a051272256c010832f00b2173428b899b009a279c191c4bd0c6108ce5f78a67065e292c19f833b148e28c45088caa813f027c4fe41758e1a00e404d828d050a014402581cd06562fbc0ba83230ea207843a7417580720144195828500960a340e6803b0002026c4da8931096e05d44f389c513a624a411989da896f0d0c0a94175807200ec0ba8a0d14d6274449f8a4104670cec65d417589262fbc01c803b0e1a0f5430385d100b212dc0d888350bc608cc19d81748bc7281419d89f887ab12e460b813f0362253a195c2850072012c1468051039a00ec04d89b507aa24c4359832b141a27e44e9894f140a24ac19d8c848657026c2f1832b12c214a44ad432b8656173428b89270c6a324c535492793ce1ba629489ee8d670d0c0a345e3936a0c940a383410a0f0ce451c44b792b60cec4a943d580720c8c027899b009e14f44cc432b9892248a191ca050a7228020a3c36b1769026e4da809b028e0cac252825d00720004191813504560f540b0897e87ab051c195825d007212940008323026a08ac4b7432b865628140af89c6865705840ad89cc8647288c0b089f4828f0cac0a3825d007201340278047064624d453783d5070e27f40aa89de87ab253c0aa894c869f098c06a432b828e097401c899102aa264c4c7893500a2012463f432393ae05544fa425d805e330a0a3c14704ba271c4938c23131909760ad825d13e9052e1468285029633dc2f1425d984626420a3c6b313a605444e3409b936a24f404d8147134a05444d34147828e141c04d818f183e0004146828517162f120a3cd4f013627bc0a8834e8137026c0a3832b1451051e262867903860044026825d028d026e262809b096e15f44e4805106460f5225bc413098a12dc04d841701ca351c17a8051068e2e7c5dd83e70dd225441c08a1e9a8f026c6a38c231391351e4cb809b14370e1c4a449c992a20e1c50d4967806e307a49ec9b51a8e307c019893d12fe05644b6493d936a351c4e48c1f006624f44b34d479392351c6a5893d81ce104c20b80e5009a094449e49c99392307c01989729a9b132c0e18c0c9a97266c0af898c9393288c0af89c89a8f351c4f381511399351e0ac815f1389330e25281990265295e4a18a57070e297a651c36f17f131fe4a48997070e268263ec49909fd128613e840b0a0213fc25085a29887039c074847f09020072263c4c70a29307e0c78d1a97c312a46514bdd8c6e068c28b813e8a3314645ef4bc583ae08125ddc0e701d20474028801c8bf7125c01581c18bf62f7a04dc1c101352ede0a880589723328c09a822b07a12e16228810c813703a407280490135))) (q (q (ReplayFast.packedGroup 6 0x2a9a386c08502191bce3fc80f3120d1ba6044808710251a4e43280f30f8919d60898115008e0252331c031062518ee00980d68c6307e40f48846820b021c08245e3844a0a4a2eac3931a05152627785488ae705ac27242bd857e0af4460863f11b90c5e0178c6a85670acc18b456f885a34da0a1c4850a9e050c12d454f8ade15cc242454980d6060229fc2b301f914ae029887a8a0f0b2c5ed44c782b632fa031c0e300c5128619786748087010c64242438876090a225c44b020d124e15c8cf2888f0a7c0784425893a322a1eac02718250f2e0158c70849302cc1244385806230621c1c2a305b906b615a81ac870312a469c433180563232195c04519810ca619c8c26862f10ec66d4191805a0642113c2d516c504de252813680ff089c03f405b894e016a181c03718d90c061578d2285bb10ac639429988aa117a142c425054e03c2137c29903ea0b72122c4271a6d03ce21580f2848702ec2b183d08467112c08441cb85922e020d6c55f0b4106a61cf80aa82eb02ac2eb85d90bda192466e810c827313e406440f380d203ca09bc02f033204da074c3ed13d50376122826f0485031e01680f51862031a03fc0af0a9101be01f8c2480b700d41e5403b80022eba01cc02b092e2f7a00fc9b5003e00ec01c806f1a8a027c6a040398076007c03789b5051a0a1417a8bbb00b600e4027804b039a05d403f80dd067a297a06ec9490702266203fc06f0076007c02d8039009e26d404f84c3064a104c20b807f0afa0f9c13c407f8672286202dc03b064a26d40c38339135900ee4d4801f136a01bc14680e7050a03a403f803b05ea2eec1a38c81039a24c40d486f3003a013c29589a0807726d4037801f00fe037402d89a901360e0c01c870d007601642e68517027201244ef8c171a9e294a09cc05b136a01bc00f807f07060374386809b007200ec02c85cd0a2e353c52983d513be01344cb407f9352016c03f853f148d01fe0d68b8b05ea007c5dd807f007e00f44a6407f850a0bd400f8bbb051a07344d480e901ce06b400e811b188604e403789b5186e130c04d851500fd06b609c806f136a30dc17a801f177626a404d828d050a00ec02581cd02ea097403f41758986303203fc30100fe14b451a8a73004a311a03fc0e301d2274452080230bf601640b985cf00fe2e5c647413980b600e43318a47009e266202dc06f00b6008409c8493123e325c497413980b6008c4d289b5003e016c01280e301d20664119807e81bb008c01280e301d2027c4c589cb06de0cc202dc01f136a04e4651805b02720c544d4809b01ba295c072815380922fda06ec28d050a03940e78097062a250c52d80dd13c5016e09c89a9136a01bc24c809b09be12fc0a984fb09fa0dbc0b9819902ea26d41b8836f097e137c020809b0a2a068c0d681cb060217ec02d8a34860302a418b41ad936a0dc41b7835b0082026c0d680a913c6131c6608b79191906b602080590bf617344ed8517198105d60208afd015201642e6851706fe14544a581a3039633044e24153936a04e400f80e301d201e427c8076829700445f94139936a01bc6a7804101361c3402c85cd0a2e00e44d4814b0272013450d89a08297010438680590b9a145c01c8049008e178c60b898e82730c544dd81a91981027e1a48152803f000401c802d12de0004037828d050a007c262809f0272074c5e34139800200e40728bf6813f01bc00f84c5175a26d200fc01f013e26d40378d4f0002277c4f78329135d007e04f8001007200c4037809b136a04e401f8d451a9e0ca40d4801f0b9a145c60b813f097a294a00fc001007200b400f830300b1037601f8139014201642e68517182e2824539409f800200e403789b501ba027c01f802f005a00c400f89b5013626ac4bb896b12f602a402c85fb0b9e17340b98b970a2e323460b835b187a261a08bc1a3181903760378001007203744da802d09860024209841712e6308c527814b07ce2e7206ec001007200b44b6409f89860d1c5f2406f80de0d040378175136a0c940c3850680df26cc0ba89b501c603a403780dd022e007c0128023098e027c03f844703322bf208bc0dd00de05d408b81ad06020e1417a8bbb006200b44bb430182ea01bc08b82f506022eec0188d4313f10c060ba806f01ba045c0d6809b136a0c042238a5f0a522802180c9f913b60c0401f89f912a602841958058888f128c64f432b93f206a419541ad936a131c0008bf8822f03740378175013626d40d68117000200ec0258ca31402111c4f14117835a01bc1c28116888f25640508c470c690e164da828d050a153c4984117835a03740ba809b022e28041c1802d12dd0e0e65189b4822f0c040d48117007a0cac199c0a100b10cae2e68517184a249a180c083022f14a408b41ad80de05d418089a90656014405081ac86570bd45dd802d00a234f4181431781422562181c96f0142251a180c17500de0bd45dd802f005a014406e809b136a25bc4b5897b0a520dbc4c384df1a7a251c01e85fb02e612820d6cb8b022e14a44a741178836104c20584171716258a06ec53d1351027e12e89ca80df05d44da806f013e037400f80250046045c1c681ad04670dc44d641ad81c603a403f819913960d4c0c341178c6226d206ec09b136a038c07481170a7a01e46518077035a05cc0cc863d01ba) (ReplayFast.packedGroup 6 0x3b2122c7c30fae2524122491992b621e248bc2cf020904d624f813491e30a7c07848db858e08ca45fc03718dd20be30f85f08cfb2e3c10f45e98cfa17a422341b7917e245c16688b9117e253448b81b7105d22e60f681fd108d228e00a800700f103be17c82f3079900ae07788a3171200ac4a3843d0aaa0ea41cc8a94914703bc1b180ef0056160c03e48a180a6202a060c001018108de11b80330469054e0e98153039d1fe6005800100f51fce22882cf021119fe1678b8481df169413385a501de19b61548c568cd70ec42d6c3051745158667d823e89fb129427e45598ad616b20a1c2110ac215640a1465d8b2a2f9a30cc3b1086e0c141e640cf88ea13f2065c0cf019600722fec1fd03ee20ea2c1c43d128d109e10282e886e710dc5dc420380020252077c5830bfa0ad401584270406157c0778b891522155415ec43d0b4503be01580ef0bfa157c15a82bd035a168c1b9807c8aab15543e8806911290af615e8d328bfb160c2d245cb80a620ea2cbc053109d160e13380ee8adf259404e80a3153915560338c0489f3204c46083e9115103be07783630b05107e16680890a1e11341c983570b950bb648e82ed11590d8e2af8d32848b0594335420d810a186430b417580a621e2077c02b1232083415a80ef02ea1f5c3e881df0b4610f403e87f300d609120bac0ef041a246415a85a3087a1fcc01587d100d6168427385650ff21f5c0ef8801059a05d43e182d506c50bb60f481df111909161038a9081df00ac12281ed041a0ad448c85650b42168c273841f087a0bb444a80ef11450d8e10282e481df01a41cf82cd0a1603bc2f085e70cfe192c336836282eb02140ba424580562204033820d056a24642b285a10b4622e4273841f087a091449588b485db0a8c03381df02ca197449e8180841b083460840dd859a184c31180dc841b0bb4015820d11e10f2602380d0841b15541548919005607b41068211046a048c2fe88a109f20a8c2cb420d8aaa07b41548919125e05942b788db058a08342c78916841b019c15180df01da17842f3862b0c1e08341e4817a925f00ac2aa85fd1141165e0b2859701d923c647888ad0ade223248cc55f0b0523765ff80011815160e2c185a490630d7419841b5859a06d23ffc053108d045616a81148adf019c0b281ed0add1bce16282cd11b919ae286892e8cbb0a8c12286f28c631ba44a845fd8bfa07b431885af100118c60b280670adf15bc2f3860f0cb917f645085af1145165e49e817a8b0700ac10282ea8aab25b445f454185960b3441844f99142019c3ff44cf882a10241e74427884e077c0f2883a884f211c0f8888082570e4c09542bd845e34aa0d9c5e70bb604ae04480aa805706cc2a0802b12320af44a984e709f206544ac81d902550af61588d2b045e18c2078c42701e100ae48c85410366165c1588219057a11046958b6905662e2411784cf0b4e2c6427b802a857b15040d982bd09ce13e400f84cf025704ac4bb42bd857a059c48c81b30562067411685a0899f07fc0fe8852857b24642a081b30b2e0ac410c858312a613dc27c82bd1a560acc5c4822f00562c6215ec5410b0606cc4a984f912ee26a4095c5b7057900ae0b981890332133c57b8b11092a00ac09585fd0cd60efc2aa42bd8366164415e4953835a06ca48cc1b30abe2ddc4a9463188822e240ca85a6857b0af440045838c62214c0f288ac8a83099c48c44cf862632a4018819a87ff11e423f851086c7157c0d684e70a820d8c26983ff099e160a4a1c4cb0a25246617581b305620b9c14082b10abe06b40c7823485c704ec0db40ef80d203ba0d9c2e303660b4c2d241b383661692483c2a716dd06ce13382e305aa0b440d989071a3a05140268aa517a602144b6490783660b8c168896b03660b8c16a895b12322f4c4b68085120d24660d982e305a2256c04185af118204ec4a142e385c61692088c3c712320442171c26716fe0bb4171826712ef014c429497381122aca4b7c113008e04524b2ca85014e2ada171c2ed12ca0ac417188ad05620b8c42981e5161d2596029896505da099c429496d8b5e23024b5c5af11b9259610482b105cd258631185e092b716bc43d41b385da23c413381b2899f15a42d641b385da23c415881b305a20b9a0d9c2ed11e20bac0d9882f11b60b1c17688f103b2080445f894d122e06de04286170a1606dc2f941b385da23c41588c0681bb08fc13981b30b5203721f4c45117ad0536267814d028a01341f4494d929a236a30cc50b0c31251e15a8cd8925724ac2f3442387320414043894682eb0e7c211817492b3026c49187c500d221924abcc2901e50f260918234857b0a6c48682bd0791254e1d4839916390f261e480f292a30e64055494f810e2a0a4a6c879027622fa4a5c847010a202a386c59502d60a4a096c2b1025a158411a461788a21c320dbc617036d25263e180850fad251e5ba85f2928b02ac2e48610821b025c554408f85960432046c08f0119250e5558d1d160924f630785e69273045402e8674926b113c5eb428d802e024a144c2bf0582204a13dc28904f60a3448f408d811a0072099c235046e00cc099492f82160b2c30c492b8c961752494c29302c606020b6c16d03ad249e07e8cb901fd247e5bd8c65052524760f481f51101246e0178c749233012461949078276)) (q (ReplayFast.packedGroup 6 0x1e921d0c3a107461e7a400c49d09b215e44098800818300340604813902616bc2dd887a9027204c2d7886084ef0aa413b82e690271fec1fa85af10e120062bc84990fc6127426c885f10021f8c1fa83f110de21d4408c42f19bd1fee21787fa90031f8c400480b89da20f2400c8790fff16d443e47fb879a103422f47e3855e16823ebc42f0cbd1f164838c2902111d9e2238c2904651d9626182788e9f022c67541ab857206aa13ac2ad180d0506217829881df056413a40bd808a050205cc047017102c62b180ef017a317405883d28de70fdc1f9885a8cc705445a2463b894e0c4a310c04d1811023e042808e8c2f02842b744f989a212121b8c4f90142029454141e986e207a213bc28104ee08d2009c013000a01ea0cec11b0339185622085a68c1b2c0c0f28a070bfb05644ea45cb8b9627da2f1c2a917e902d61da80b48b970584512419d823e067200fc4e7003d084e24d849f046907e624e831083eb0fcc3fd41f187e622ea0f7cca9046902d610980b48123000c000809083d3128c33141e58452178a0eec1dd03d207940f7883683d321fc42081f10ee507760f481dc83df076c0ef875683bb07743b281ef0ea107a60fa81e903f220d20f1c00b0c7507760ee81e30e9d07960f281db0ecd10e621c861485bb01b427682dc8b2f102c690809a8ac3083c2cb81510ac1165e107829f07d220bc10d4561859e15841f4455588a2038410782c90b1e18b42f781088877341410d40ff887603fa295c525156108362a6820d0909143e02380d2879309cc1e444f99522027455442038006080a225c0030002024a139c013001a0242106c14b002e02420d5c4f70ab616820bfc44d0112143a03fc2050cfd00ae295802b00fe05fa0d4c2cf0c2e02140d44175892619fa03fc5b700fe25da06cc2c9035501fe06c807f089605d466a807f055633a433f8273117234cc2a887ff114213e410685ef04da187410f444b80fe0364249817481b301fc0ba844b05560e2c06c81fd0056030c563444b80fe112c0ba41a9998a06a2225c2ab0716080406c802b0186112c2cb87ff0a1604ec5688cf91589088e2a88554843b1a14176407f8b6e01fa0dbc065171101fe015807f02ff014c426407f8f8a17f4015807f10a6082c44685a5024a34cc6598af680ff16bc2fe81b705a634442e582ad01c60a740ba8591088234cc683855109ce1bcc092817f00ca040403f82230526058e31081630c1e05f20bfc125053a05fc306861f043a083c2cb46f38aa2164414e82ad01c6213c107821f0c42183c6958b8900fe019449441758b5e05d2171c57501a506de15685fd0056081433f8ce90de606dc6998cb30fae20ec440888705c620423ebc7d7024a2bda3ebc8471016059410647c580a603623e1c2af19d11a4e670867c8d0705940ef841e8c5b059414e862c8cff0ab462f450f8a1e0bb233ec2a10b3513e6379861709f118ce0018013018909ce139820f103a06cc45446319a561084062462b92ae0412308c2b91691172615c82928ab3129427d4555853e19f4478454d802a003c04844f58026003404a44f19852111a225c2ab19c511265c78446876f00b405f40d981b221ea086c54d076e085a06cc0d90892335408644498b6e214a10ac21504b5109e16483c5835615ac34142cd88f6120428841398026001403c40dd802601e206cc10d005603743e2884d129621ec405829f0cfe17bc2ee869302720e4c06c41398f8a00ac426829f1016252c33f85ef0bba1a4c08682ab027216bc43c41a983da06a20d9c1ed041906ae224855881bb037408681ab059a20044608393036624321c9c2b9027106ce47981e9053606ca166c0dd059a16dc45642cd821a06ac15c813901ba07b42db802b0fc62324473829f036701a40d980f28357169406ec87b12b621e41c9884f00562134107858f108e0b343e2829f01be0434155813910ca1a4c03485e10bce18ac2ed88b9073e03740d580aa87270b5408682ab19ce256c43c8847021a0764015884d0f8a0a7c155813910ca1a4c03481b3873e06ca1c5c43919ad0bb61ab839307150b2e284850d11810afe1e280c2821b20ec08688530b6e21ea144c43d051109161d48a94840f021c225410d821a1f120c0c42b0ba9043648c810d0302019c15188650d2610ac276892a83030b4c1578d190056213403382a301da0abc21e85a30192139c03382a30bce1794307861f030209cc2a8821e821b24641228881057e204404281ed05da1f44165820702190bb601588830fa20a7c2aa889501e60e7c5b242cb855e00ac441843d0b46042c2f785dd11e2157444d426f855e168a122c26f048a0afc40988ad05821f5c03382ed08450a2627a855b0b3d09be12282bf05da081c1378949021909c621e80c90b4613c427a8c6684df0bb40338a9111ba2aa4042882105121f0c319826e848b0afc0fb827104890836165820c84e3109c15f806705462464157891d04e222d40c086110b9218c248ec81300ce108a374c2cf084515062618484884f0afc37485410a1a109a15fc2bf107518562ae859e884f059430a80670f850afe213892f123a0afc03387c30c6609bc429492f900216dc3f1491d915a16dc46042bf857e0b34479442792320abc16a842685bb342449e82dc8de71bcc45482c9118122d627384ed019222d23e1c2a30bba) (ReplayFast.packedGroup 6 0x1474530814b02b227920c6c0b106ea127c20c849f0386094407480b1062a0dec2ca85930236297418b84850982131453289e510f20bfc49b891b031a055450142ff891e0bfc31b8b1509750c5e0e180b114ba0d7c5308251093e0dd42548317126e0d8428487188953070c0588a5d06be29842918a0286bf16546a441c38b2a0d7c6a4835f01620dd417281c314d212a429b8a068953222425441c386be132c0e180b106ea0b94074853102b227b2265c35f099e165414782870a22026426581cc899f03a433b84cf02c22752267c15901d112a61bf895c86bf0df41af8a6d1456325c4c4435f86fa02c41ba82e50a6229e2128c0b106ea16542c8835f1476127c128835f147602c451b85950a42352452143778b2a1644252818f0a050d7e0588a3701d20df41bf8a4312aa19dc0ac89dc84a313ec51f40e9816203a41ba85950b2209442ac8a3e84a302c40748a3704a214c451d4251893e02c40748a370b2a164c08d8521148612fc1ff848481d3102420a8251195a0f34074825101620dd41728a5d195a298c2c883bf10de13a443142ff80520bfa172c5950b221562074c251195a02c41ba85950b220b941ae80e9093e13ec24f85950b26046c53d86dd090a12fc1a5c37d14f10bf61be894081d30d7c1ae837b01d20d2c42d82fd06ee24ec02089830cd231a4658437784ba289a1a5c0b1062a0d2a074ccad01620c541bd8591006608ac25280e914f50b9605883750db20dec42c83150b2a164c08d834b093e2082128c0b106ea0c541bd897d04a20d3442c425186ba0d7c4c2825d124103a61a581ce8163164c2c880b1095232b42678567045a25d2058c2e509660944058831506f6213c26a8665162a03a420a8409079a0dec1bb42e584a202c418a837b0812105451d82e5079a29c41df837786a2216a172c0b11141094605882e5114202c41728a3b062a0d441bd84090b2210541e68a71077e0ca447c8637162a30b453a899d04a227a40aa8a0709fa166453442e585ca05640b089dd13f6070c27e8a430a3a28fa172c0b10b2616441728377095232b411684cf0acd0dde058831506a20dec2048415079a0ddc27e859102c2284c1df88f90b5e23ea1bbc41508120f34058831506a20dec1bb86d302c2284a369c3a30b220efc2cc88f8874705845054377882a10241e680b1062a0d441bd852f14f60efc0ac88fb13da070c2848a7885cb172c27e8159144e276428e81c31455073e42f885b0aa6212a0e1c5950297070c4a1403380663252058c3a306ee073c2088315082a15a41f1849f0b2a164c204811b09ae12140a58017001204d405882e513f60f7438d83bf12e232b450942e588220c5420a856907c60f7436f81fd0d45073e1bb83a3093e16542c9811b09ae12140a58009026a09fc14381cf0afa0b944ca825113ee1b4c0aa89d88da71a440ff86d4839f073c6198263145d073e50b828f050e27cc0aa869107fe07b40e786d28d3b29f4656898886ef0ddc27e83a3093e16542c984090b22046c26b84850296005c00481350162226c28488910d3a22a42d787149153164427486e380a61b8a34ec6ab09d21a72448c5951121226e2c887190e5a1c842748a3f077e210e4c28cad14f50e8e45688a9093e30fc1bd828f050e16445e581cf1086226c28583a2908721842858842915b127c61f89b891530ddc1d3489b916616bc458482189ae121220cc5950b2213ea1bdc89b065e26c21bbc419081213f4410837a86eb1064204837704ba0dd241ac3791769066644a819906050de620c840912ce20d41bc489b8682225419c8a3b064a32845da88bf1142226c53848a1995a260244dc4150aa231041158a24912b046c24f85409123144453c488d8a7a27fa27cc5950b260bd427c487b8a7a149c50746b3806632920cfc489067630aa0ccc865140e1324536819f1276066443d419f90ca13245368a07051e09fc032819f0d6614b452c451f8a3e29b22a0c5950b260bd42a0488983920262443c021014e0162441c50911650bfe1b082fe89fb16542c884fc910316546a944fd831e13f242ec85d13f521fe2b883e290f7148c534487993ca011452448658b2a164c08d82f309561212429c2f50b2a164c08d8853090a12b42648c4f10bb14a452148578a5229e2429c4a50952214c25a853313d9214e2998c4b14f5213e2448487148905de0bb8bde909b129c3eb484789da13ac3d540f9855a03e241dc15f02b22bd2063c0c710750ad615a843319b120f622a82d50225167e2cf883b8982136a41bc023176d20d60c68302905f00fc0aa80589043063448d480187ae19c625e86708fbf068c195459f818e127424c846d0afa13043ef83390b3d1f7e19c8b4e8f3f16f442b459f8a3e14445a8428995f2054458240c78f3e126424f84d90af220042cf88e110a2341c0d684390356168414487df118a222446f812500da13b456b80c71535167e400849909b215e4410885f0b3e10cc2e0885c904315e42be84d9093e126424e88011042170469284390356167c21988f71122049441748218b6e2082417cb43077e2cf2410c905035a233a400c79f09b216f467e479f8af2136424c88010f3e015c41047bd8f7a16d43e048218fc6014c3d143e588a60f923cfc80109b21e7a40ec5bb0b5e1efa409c5bb005510de21b83cc8f3f015c2d783a380a6)))) (q (q (q (ReplayFast.packedGroup 6 0xdee3a7810a86f3008c0a8803f0a3213821bbc3770b5e16dc42a43778f3e21f21bac02b0d49064e0c982af041505560aa8c16866b009419a803f1a7d002602e802d00110cce2198455057603f4664842116c6044c02e800884630ae430881ab173213cc18a403d807a0cca110c04b063d028e59880a3156507a62298bbe832f1a04667402f805e065c1188220806300c40f48313094e169a004c00916d9032e00480ca84e3002413841438012050a046c00901190d86004891e84f7002413d435f8012273a18ec0090a9d0c560048484803b002400e42f9866a20c217bc19517f90bd65d7847506b103be01f80ef05c90bce1b58b7285db0f5431c888685cb00fc41b42dd8a1a142445e42918a1a220a143c28710da0fbc435428787e60fb4439401b800a0c7200bc3f31139002600d82910012005c14382e4851b0b44146426184c22f02143cd0b07e60a1a151c2a301e10a361308c8884670b3c119427d95fa056c331426f85460b7212ec39b074109660368a8883130e4468140db8552036a080c2bb0201054e168825881b70b5468b401b8012005e01586a680230bb432785e0801300241af8433002209f45cc84e701361a42008c00904ba118c18a801700220d7c00d80930866164423f847905ee0be420e85110d5e114c06d85b70d31036e35186af0a12006c346828d08fe11c417a8301006e13fc2bc8bd50d2a022c55c83dd1579006e219859105ee0be4179400986be118c13783a5086611fc23c801105ee0be41b085110012006c2098b8b0a12258c04e893e803711fc23c85110b2210cc00882f705f2005c20e84550126142454b809d156100262c88433051a002417b82f9002e2fe403d8079083a124c6838d3308a611540c4857900362c5c2d48b1a8037005c008809303fe07b400d86c30a12021c558401b85ea006c008815319aa0b5c38280db01d10d86231826f074a0d7c219859108fe11e4008800905ee0be400b836117f201ec1ba841d03fe07b428884550e161be40498bd486c300441b08b8b01c6039438c86cf0d6e1b021b0c4330b22004417b82f9002e10745c4871908aa1b0404983610d9d0dd62198591051a0bd400482f705f2005c5fc807b00f210742498d3308a62c4c392857907ba2c6a137c26f05190d86034894e86bf0d7c35780530dcd0d7e2d786e30d550d2e22983e2851b0974146895f06961c0a179c0e505e50d2e2db8710862f159c2c5428d862e257c12e834b0e220a3422a845f086616bc387434b84ba089c3628087155e0ffc295431784ba257c34d4315874a1a6a17fc2d5195d0a36008828c85fb115469a4177892205da179c45508390a462e0829085e30cbc1a0833916a50b962da85bb0e590a462da870a850f1c742da872084bb0cbc12e426f88e211e426d425d85e60bd4192847908e20d0419c84db16a509461b7819500f5092e15482e8848f092c123422d88d614d20e0c03d01460cfc02c41998082008c0e0414788b62ab2074cae707ba2bba058cacb077e2b4a01bc43304dd00a601b80b1144200dc0588029095600cc4be40b1805222fc058822d195a25d2058c029016212ac0198968816300a405883490b1502c62c58029028e21942568895097e13042628a1d144e28ac51789d905e2137461681190c8228b4246854308d100de1288029095602c40748033006e25e444a819912ce29a201bc0290162094401b8a5112ce223201bc0e9071a00a412e8379006e32a2074c0e9016200a44328287033229344ff84bf0a5a2952143c0e90162223412ec02910ca132443d40e984a200a44b38a26816309441c6802910ca0c54058883512ce0d2c25f83528163165401482f30b2612ac0588beb10ca131443d80e881630944014886505ca02c429e852d050e29b453c82910982097417e8a7f00421282143c02910ca12b41bd84bf14d227a412e893b00420bfa058c2e5008209440148865117e0dec50589d504ba24b401080b1140e21ec14380590b9a145c3ef8098816312fc05842ff8b7e052a172c2510152029c505825d12590a46507815513e1094601488650a62094429b8521140e12fc5074251871a00a4432883506f232a401b852105220d4c2648250852312fc5154037805212ac01b8409082a2e42143c28f05220a1c2e581610c190946298852114d903a61be8a6c81630df4507402981d202c40148a4d04a2325c4bc425181622872014c029112a03a4440851e838721bc2d8887081d314bc014c0b101d228cc528825d126600a40e18a4d09fa27fc1bd8595014a14a452a82e50c120d6c4f084b70c7220ba0e1c4fd13fe097449984a506f616542c9811b014a070c4f084c5090a0ffc357850914a9070e052859502aa00fc41785cd0a2e305c6a48a5481d30dec2ca859302360bd444a80e9147629a412e84a509fa24ec27c8485140e00a44f484ad099229b40d3814b82aa029401f8c83105d03a62ca8d5301d213f451f8a79095e00940a58a3f06f6210c0c6cc4d07d5052e27e8a2702b227b426883c7133d03a608d80e9029613e425283a2829705842fe40e990ba0dec08d80e90296215c25284f910a5052e244837b194e283a074c37b0cce2e5c0748a0b04ba24b401484b706b60b92074c667172e0dec2948a7904ba250401483eb0d3902c6058837501d2070c0c68a590b2a0584501837714ba) (ReplayFast.packedGroup 6 0x8c58d8027153201741c28332804f020c01189bd13820cfc053852701dd008e01e8b2706720294599803d164e125c011803f008a2cb40a78027153200e45598c81166202a41da83350bf62ce41ad835d02e630f459b4039814200e2052c03d164e01145968533064614a459b81a312622ce201ec03f008a2cb40a7803d1666029460b863516722acc65b83430a7a2cc2052c0230c0a145c5d983c702ba05dc1928a99030e2cda01ec023007e0114596814f068a029408b8ab3034a00f42e785cd1766145c0bb813f166e119c0c38c791531045e0228b2d190232dc59883b51671029619e80a5166100e60d2814f092e045c0bb8039166e05cc0a5832302aa2cca191c03f029e0cec0378517078d055661e8b39067205520a5c35b06de0cd459841178bfe174419c803c814b01145968347098612745d88001075609e46878310808b0cbc19184bd008a008c08b8b31065a2a6401380a5029612440aa81a3166e316c59c411780460c8c25e8045029e0df40548b3905ca12fc2e785cd1766145c0bb813f022e2cda196c0230646053c64d8b27092e0cb42e685f90c6e00f40bb8bdf06622acc59b817306b60dd2196c4bd008a145c60b813f0b7e2ce2191c0451666122c196802706450cb61968b3286472a64022814f078e145c191806f1566068c02e8095008e2bba1e3c023091617342fc805903ee2f7a1dac0a902ab0b945f4815486eb2ff4280842100f90cce2988b3685bf2b540048aee85bb10a41ab8400859b0aec30a428f800a000406b414384c6050a141c4450a0d055601f815484ff11fc199426185a209820d3c283034d050e16b814284f70a942a44027804e131a0f2c02903c9069e147827a833b16d4438419b876a0f3a0c1c5910b91048602f849f0242017c16a82d302a6066c365854d03061aa20cdc5af0d9a15343568183810a2ac20a9c6f50b5e1bda090c0b1090211ec5fd40b1893e017e00f805f02a61a9202fc01f0b6a1ab200fc05f003e066a02fc15306e9007e0a9801f08fe0dd4169819d02a6017c00f847f06ea0b4c2a6848108f6144c5c48065023a060c05880850be62a9c55885db034e02ac1c68146803f04842c8801f000e005403b82af05a62dec491859708d1007e1698201003d04860a9837500be04840c1c5b50d99048602f819d090211ec289854d016202142f78ab10bba04840c184ad150601a42da871707261bc20cec5b50ded066e2e085b50e11055e14f80f282a70ad400c405f81ca164402f41218d6a142c35f411f823e04844db89b9052504062208100823700642d785bb0e5102c6222808e803f047c09082ab033a007c149405f85aa0abc5bd40198032001c250805f055a02fc0cd83d3090211cc241811b08aa0f1c667845f08621194281827f0162118437e411b8942046c13281528237001c250805f055a006405f811b05c22b2208dc019001e0344250819b000e005402f82ad00ee046c23c809306e1046e25082eb0032001c05f83d308e60474241811b08a6334468783c7080a11941f3857d02ae02c436d405f8336128408e8007023e003c00c812102360054671805f017e01dc166840508061024205829305aa0b4c068854d05ba0f9c56482df0afa055c1b8868e85bb128408f82cd08160484204829305aa0b4c2a683d3090611cc20183c70336001c00a805f00ee338c23d84790aee161416f8370859b001c02f8019017e1284671847b023e003c241812119a2117c06b85770822104c1498b9f059a0b4c16e8ad080bf1284671847b023e003c00c84830242038c21a805f19a210442bb80d705262e7c16682d30951066e250800f00320aac671819b086a334406b800f08f62e7c2408cd50a36120c2bb84a995da0b7607482dc833712841558ce307a611ec08f84830242046c23181a108621214668845f0aee10442098293095206741b7819a895311ec23982df09b616220d0c48108e6047c08d88a309f6068223cc3d30d2e12a43454461959e2b4c2a9847909de1bb21dcc50915a109fe1e98473000e120c2b3831301621c7a02fc43519a2038c00380190906333c23080c50cc20ee407e827f056e017c20e44a187a6127e24f85bd0941130623d8473023a046c26d84bb90762c2c0a88afe85c71aa42d786ac82a70474007801902420b44171815289531aa43508689085a1d9c16786ac82a704740908152894f15ac12044a18b6e1caa24fc7070b5e1c221e9c3d31a620064318445d81c2113c25343d38942001c00c80bf09760f4c24f845d095a1a7c544806700d21bb41c9871288bb0a7c07883ed0bc217b42198cd10d42245c39143d3886615741e883d308b9127e219849f0d720fb466886ba87a70f4c25444bb8866334422f849f08aa1b1c1f686c887a710e42ae836b07a512b6003801500ee0e4c45144a9890211cc1c58439057213fa253c3571931128667886ff093e0fb437e449f8866001c00c855d1a6202fc0cb448d88660a62242c3a508c511fe071859105762dea171c2e304b511e637d85530e2511c61708b7a88d31b4403386b08483083c1204419880e13921ffc39119dd0fae2b7861701520294543435f80d601a43ea41d3908e1da4274876e839b074c1af81cc87ab002c0008078878f333c2b34011802203ca1d1c2ad086a332407e883d0012089a1d0c3d1147a0f321cdc06516cd)) (q (ReplayFast.packedGroup 6 0x347c2d187af09ce1d742a888f1024a179c2f2860f0c3e07540be40a58402099c2f140618ae215b400c400788ae0bfc16a8b891a56001c089402d8cfe0b5415680e31a0e05d40308205052602bc0164031857611040188101006a016c18984a30599028e2298b94813f10c414c409d84f20c7c2358001061d0236187881080f710cc22f40778bee0422038c431174901be1548bf080c7111c4b0824080bf1f942d787e680bb083c111405980d605940ef894504f5012e1338d0b0185003e00780bf018a01c407f404982ce075a004c28116f9001e0038008808b001c1184043800e0e8a01fc0070a8100f600380ca8073001c0a1402d800e023200ec007063900660038314801f0074003c05f001e02c400c800705d602c2013c55d0c3100960b281b4802b168c21e84fe801f003c39485af0e4d003e2dd800e800f017c24f802700be001c393800f8b6a1caa003c02700be005400382ad086a003c10086e1124e1214260400f8e56120423d86f50a26142c090811e800f009c02f86bd004a001c00a86e10982003c3778077040a019c1698923124a11c4549400f804e009402f848108f6003c00a82ab0402068437a83a50a2a025455d40278162009c154811a804f009402f848108f611cc08e84830b5e16ec015801905ce0b4416a82d30e021b340a9820d010a1b9409d8ab48033099c00c402580be0b8a011c43d0b4d007e00f8b33004e2c9c19b8025004e007c1a88022804b00fc58d801f166602a40138b27007a007c599848904ae007c599803d004e2c9c012818d167600b4559804b16422bbc56a8039045e16cc0568b0d00de13840d1823d012a025c5de8003021e0f7c0628063182900b600f8b33007a009c5938025031a2cec2448043033e0eec60e803d15aa312454c802d16422ea45774043807a007c5998027164e12245c64041802618c201fc01f00b9008e011803d938626fc00f8b3302c22c6c5908159161a057c580803d0a5e2cda01ec4a5031e307c0988003000208a41128149037211d40b882470289008e01e8023165a009c5938025003e2ccc33485d1008200fc5984041803e2ccc0138b27004a199c5cb8c39096d008e0138b27004a007c59980411306199c3348b970ba212dc02c835b18d2008a01fc1c1156632dc06b403d804e2c9c00f8b330912303c26a8b2d003e2ccc25a80a4807300fc58685b315dd008e1d38b30803f009c593833915aa00e425f8b2100922c340138b27192e2c040118151163615fc59d803d077e0ca459b83cb0c7a126426f81730ba62e1c63e82e5003e064c138403d80462c6c0a88027164e125c01f8025137e270c59d83bf06520f2c31b863d02e605e428b81bf15de2a6409480ad005a086405f80c5040a03d407b81a3038e06f41e6813d05260ecc11e8cbc80732ce401c8b3709ba009c593848f00922c3425c8b21007e009408c82ef137a270456a8c971602054401e8b3b077e0ca41e586370c7a145c2e181bf027e13842a28129035e18b4312824080732c840248b0d007205440214039964200e4021cb01192e2b5201cc049161a2ce425c8b21007e009c5938025137e270c011849716362b5401c8b3100f62a640218ab3190201845968aef013a05cc5ef85f9162a011204ec047040a082c0d181c505c204fc14986070492190c400407b832a00b4105836f040a2ff4169816d00f500e60248b0d007e009c5938ad500462c6c25c82ed1532065401c8bdd0409011633883d7017100e60138b2706620d6c0248b0d00462c6c01f802505da0be454c8b37005a30f417b8b39190e2aca013cad5004e2ccc01c8b01192e2c8201cc027166600e43758b2c8073009c599803902b6054458d8b0d183613145598425008900e65778039161a009c5998c23164100e656a802716660cbc051849d006a26fc4e184bd15de00e45988c9b0692027c1b28a9906222cdc1e18491024e05e42fc83790332145c11e809d06562acc0d1810f0791028e56a80271666127401a8c7b061e2cb41a48b3101462c3401ccaef06fe2acc02380388147009c59980499642308c577402795aa03bc1928027161a045c59684b30092016c59d81551602057c32c866516422bbc58a804d049e35445de404981462cc40138b0d022e2cb41bf8ab30092053c0a540a381de2b540518aee804f03bc56a81591642009c2e78bb3017a0c14053836d06d62a6459b812715de1acc58040bd804e1744334815901de0c9456a805b1676121c65a402782b203bc1928ad502aa2c0424582e5004e0d0c5968aef015a028c02d8b3b0cb2199405e8517008e25cc03740a3815a00d4182836d06d2198404040279662009c051415595aa12ac0198b20829f053c33c8b38829f045c5968b2115de047456a8035015a2e9c1278145011a0e1c559411781de0d0c598811701ad052e29e8b1a822f03bc1a18b310a7a2c6c6a6833281df2b5430d84d30b01035e2938b38815312d42578b0d1672014433c40a78a722cc2052cbab1619017629d8b32808b0dfc598403d8afe2c8201cc0271666054401f833d00720d14596803d07ae19c432286030ba60cac44381a318022a6201ec02316360544577833d15aa02b401f89bf138600f42e6888715320b7c0c88c0901ae0b645bd403d804e2ccc0a88039068a2cb405c8aee8073054419e87590dae029c16f8a98804f) (ReplayFast.packedGroup 6 0x342c2da805307e621c2020c091002f032c0078041002e03e4157859105a6016405480e31a0e34cc1b1822d0ab6155c1b08cbd020102a61578d0b00fa0b9c025825902a9016667280f8808316d43b84017802e010402c8d0b0199016600b85b50b76230a00bc5b5002e0164020807f9a160fcc4844017815201042da8059002e0a0c685807f008216d402c8d0b002e09bc0fa40179a16003c00b40a98b6a01640078041029e001c054407f800e0fcc41540598b6a057400785b50082116407f80f9022a046422b816104de016403f880282c3204c4524115850616ec4524059822a01620aec5bb121d05561f9873481ff0e7407f4115810604520a9c35f0e7a01b43b8414f8e7a09bc3b8414d8a12205a073c06101cd051e2c682dc826b0a7c0aa402583c20092037c2d100dd048616484a6823f052c2d240d7885e065a020c5c10296010408680d70b6a22ba06bc0d7023e09bc2da888e823f0ae41c5814e8227251c00980c480832e2415d8441128e0e2c0078040821b16d4474400f82a6335400740e78ef6022c3a640dd8ac21d82007c00f01f2054c00782ab08b20e4c1d4839501520b5400382e700962b32054c0dd0b6a02a206ec5b50ef502a63a680a90f59011619083d50089003e0a98cd5001d01860438089102d011606e80d0801f054c1558459001e024468583930132025c1d4839701ce018408684d7008a044c2d081210b09044e20385570b3a15cc094410d813201841c983a90356342c5e684db09862cbc5928b29064e0a42073c397013209940a68b09028e2cbc0d880cd8b6a07c2048c0530b761ffa007c15305aa0aac00782e680c306ac2c485470ae2018408f804502d61062007c153001e1164048839300960432048c15301ce0b5417f8267001e024422b8113019a116410180bf0cd604361d48397159902460a98267001e030c13280e708ae0b5408982ff01ca0aac33a820302d20244086857d07c6320422d8acc821b099c132814d021a12ec1f981c2821b2f8409583e10b01039e0a9800f08b2043422c839300960eb412e8acc816711ac631407388ee136a018c0e70b89003e0a9800f1a160e4c69984410062341c2ab804509e601cc094831906a101ce0a9800f055605746748d330aae04d468381ab07260d8c685800701c601cc0b382d3039a060c048821706ce02cc1f3407384ba11641d6814d00e633d413e86f282bb003c680815282b3151c18b400f96d2054c007826704ea029422c83970752025c0ac400f96d2054c22c8397075233540ac809709ea115c0074159955a16ec2da80891185043602a890081231054086829280e701cc04883ea82af19ec33e4155841e087a065c5c10195052e2e0814a82a717040a981170295054e2e0814f8b6a0fcc476414b8b6a16ec47a4149876231720a2c405080615c443f858106320c6c300414383d61d4209fc321010104f62da87b4826f0adc07e4135888215c4022412b826a22fc1a8412989ae136400c4127917e31dc1e641218ada047a08dc13b047d04662dd883281ff0e3c3d640f98b6a16ec3e0400f85aa25bc15b80951272000c00780f881af16d43f340cb8b6a1e72042c0111a1616d41f98910805b02f422080111726029c68583631a3e18c4016801306de118c065402d805a004405e82af19c603542208b931a3e0d8c09b8d2b1a1600343188d33014e33540ca827305d615fc08d8145160620244228085154500360068001018900b605e80110842110462285911a160d8c0168631015a30ea008c119002202f409080d7072603fc05381ff024e04a403385b7084620b206bc0bd091a035a094c5b7113d048609e811991de04843f0801101ae02f405383930232222c033848d0dd2207a090c01101ae02f405388ef05fa0e4c40f8119059e04aa008c0bd01ae0044053813f024204a424680fe82530ad409485b70ffa18ac246882c827f004409ec0bd01ae0bf407f80a703fe16dc416812b836e108a08bc2b90715004605388e50022207c4778087089e245c284821c8023004405388e501ae02f416d827f0fc210ac0348433056a231c0ab85e70c96175427384ed17320ae444540119156029c08b88e501ae23bc285844d0d0602240bf841f1116195413685df002204ac1cd87e081af029c06b802a82530a6c14b87da8203085c0098100824f16dc3fe41218b6e242a08fc4f709e6006206bc5c101ad047628683fe823307dc08c411b83da07f4422411983fe222a08bc1ed03fe22aa087c46f08f904262c2859f0b1503de0c2818b052502f607b80bc81ff0b0c160882c81ef029c2d7805310ed03d616387c4811f021405585d70bb217b43248cdd011d03be216844681af16d447740cb80a60a1a05ec0a700a621d205cc5b50b762452026cd1d028a013461d40b1851a188413040a9889e02c2053c0a90f7616bc3dc8433014e0ae42d18b990b6e1e5c24680b90e6e332c0ca8ce305d603542bf8ae115d205843ae40b98f7616bc3dc80a90b6e1e5c24687471a161ebc15a878111e217842f687f2814f1eec3b580a70b6e1e5a053c7bb0b5e1ee40548433056a1e0405c8737014e07cc3ae40b98b5e1ee405482b50f0212343a3830109ce0abc665806519c61e2c2aa877505a60ba43ae81d91a2902a605487ba81631434045810b0d0a0ffa054c5b50f6d029e157829f1a16))) (q (q (ReplayFast.packedGroup 6 0x58e0ab8d11027a10fc66880d7009a00b42b5801f0236332c667840d08c6196c5c184370af6182c1698291163d055e09d81478f26014c428413d99da005209dc5b71a5e005421985b719a2035e06b805d027604f415988ce827b05b406b805d027a0bf4414413d81ae017409d8d31120a04f447f80d700ba04ec69889050542344402682c7041e236c2f785f10c3a189c430821b02a208fa09ec5bd11c504ee09e88fe81af23fc09d890501ae04f61f688fa81af035c0b6413b91fe16f4471813b119e099c06d80a901aa2b8a09dc16d01de17842f683ed11f6050441482070f49023e1f6875a80bb05e402e87ef011e035e2ae843901ae1fec1798462811f05e402e87ef086633443f583ed0fd101762d787f0809b01743ee8d2911a2062402688d70602139c3c4813b07263354469848d114e10ac034839f011e206a09dc78900ba1f7444280670312013446b88d903ee123440d81cb0845017669488d1031223643c480071996206c0e5806500ba22140fb842280bb062469488d119960194003881b009a235c46c87890726335446981a9114d01362d788d880830c3c426830c807b241c466401581c205aa007c041000b01d401e8195002a01740028183014a099c0c981710a1601340ba813b01322d1a002c1710342017400a803d032a086416a8d0b173605d40618cd5000a0134007809902762b6201ec075034601740b8801504ca00f43e18d0b0402030c284809915b5005602e807505aa068c1578b9b05ce0054102405d827a063440e81770f7a01d415785831a1633940c18187057a01740ca413d82ee061440e87bd027a01d603a8190827b10ac672819502e20fa42f785dd0706111c0bf818304ce157c0d682eb031e09da047c1ed011d04c62248134825f035455f412581862b22089c1131016219a089c4eb09d220e207cc17302ca051a046c113011901ae03585bd01f1044e40880350fad01ae09e879a805301a40358028821f0cf41a0832f16b902d64a38818815f016c05780b503dd042e25d8376819f114c064c3e3080a3342062c15106ed026e284850d116d01be66780c280970ad469880c480570b3c3b3402982fa00a422987d500f6012a014c7cf0faa00a43e5802b009716bc3e9402b9a160fb43e640298b6e1f52002c0e1000a00aa011c2d3055208440858234800b008c100817f02ea0054002804b0306049459f8029055e033c0b88bad0a122d02025c2a90053005462b4023840205fc27380d909d6044c3de401584020b84070817f002a139c06c84eb01921ef200ac20101c205fc002801504ce03840ba8183053a04942a88265008206540bb820f00461ef40258ac2804710b40ab4015840203840bf817505c20764133818304ca065402081771a2a01b40c682bd0345001610082d303b200a408782e1070203840ba80230136001468984a51a36079400081bb037a05bc00a806e800b0b4c3f187bd04ce05fc1528175013600a4091812f0262060c002846f04ca085c0ca829302c6065a011c4e70045043e07082010cda32cc68987e30345008e0bf80d909d61ef4157802280df0b4c08780cf034e075c0378c3282f700dc15a855d0c61033e23580ce82cb054c03387f681b3074c180818d09da05fa03ac0e10b6e05c2020c81d0f7a060c0ca804103260b4c5c480650882347c5cd84e719aa05d40ec8d1502fd01060ba881d0f7a2e2403281950306083c003818502ca05fc03a818d02e2010422886290b8e03620b2c29d02ca076c092843b02f5010e10785530d25001e0ce80430332001c0d1c81d0f7906862d787bc833b010c0704199833200b402180e1032a05c428483ed084e061c10782b3030506661328274832f083c10d40b381662f92007c00f05950656007878c8327003c3bb4191801e1e620c6c00f0f51062e00783f88313003c46a4187801e1ec20c2c00f0e91060e007878282ff003c3b6417d801e1f420bcc00f0fd905de007873882eb003c3af4171801e1efa0b6c00f120505ae00787a082d30a9c15087328033164c2ca801882c30d5c31783fe82bb10d429f41598b7a16dc401414b8b5e1ed209ec5af0f3903e62db87c08057003c015877681c3003c01540cb8e96022440a4091810e0562045c08b0e61009e07080ca801f02442e0800f02960fbc013801081230fcc07c80911a16014c0ce40f98122342c1f9813c8123024407c415981161de2083c087015702ac6628106804f16d41fb83f311c6009c476407382b201cc2b34155889e0dea07bc02901ed053e28687d8829b14340a6414782a61eb2096cbe30a1d047e0fb883e823b13a40c4410b8cba00e2065c0cb0215046e237846b0aed02e619e83410171046601a830e822b013c0694113887a347a086c28f1829040627883e881ff0b3c1e240f387620e8206cc08b0239033621783d080ff01fc46d40cb8bee051a05cc33916ad021600987f901a5003e00780b907de021205cc00f07de02e2054c2a919c50106107804080ff17d434380d880b309ac0794041858a046a01ec21105b203940c1816905621c3401e40318062031201ec2630abe04b411b801d007a3222007c5c1001e04342da800f0b7601fc487401780a62032007c00f08b2005c1ce8041023e016403580a900fa0912054c2bb08822e242108d2b0716044a02cc5b50b82223a020c0170082) (ReplayFast.packedGroup 6 0x29c2a885690cbe008c05140ad8f8204043c2404380861ed405d80c9015902ee021808301f20b1c002806d08561dfc05d8cf10ece029a05dc0430f6a02b62d787b28107010c0028103091a05040a580748087001405682270106036c246806d0856037c02187850f82163c226850907fe0584328861d077a04d2021c0eb00da10ac0b484e9008616bc3c340b58e9a16bc3a540ad800a02b4154826705ce0b4c0648099016a017404b8aed0176002454f40bb812216bc07340ad817602b400240bb81ba01b421580bb026103763a0878501ea1e1a05dc5530e9603743e04075800a1ecc0a0874a80db001403a87ab00da342c3d380ad99e20fb4053406d80da1e5203ac5af0f5901b62db87ac80b71eac39d806d0edd009e01382a900b62b240568bec80b701d405d805b04ed02ee03a8563047101d665480051a1e0c0c5bf80050152026402e810715d9009e03a87ad000a334c05d87b5000e1d3405b82a91a5a05ec133802d0f820b9c1d782d3004e1dea03ac0751a22001466980b702f616bc3c74075800a04a469680748253001466980bb000e03e469683ed005904960a1875681df07ec07740d387aa04e40694119802a035c591410d8b52039a005c119078611ac086800b175d048e0278c09159104865d584cd186a331c12f411d81a2035c5af411b802a03445ad4111802a035c5aa410f9a5a003a086c46d06120d62083c0d503c60b5422a86748063059c16b863f0061041606c801081ff07fc077401d874a038400e409588a60dca023c097012a011c41e40f588a203d207cc80700a61d1207bc3a517b103ce10780fe80b3016408240f188c6003a077c0ef0eae079c3b940ef83fa07b4420401586720052076c33d002903661f8801481af0cbc00a40d186820052057c44f020d01ce0a98072815b02b405740cf89ce0362013c44f004d032e214811c81930ad400740c78036305205fc0111a1602f2048c091019502d61fa80148163004468f80bc803b0e94002401982ce0aac16982928013002400e801900730d4401983a500b500660568bcf009e1624132826700720064068401d8b16099413380390045002600484d90afa15e401c80b10aea095400e80bf016a006a05fc2d1015a02fc1548b6b046a04cc0c78b7f01ee026420d8572816300e401180db01aa04fc21785b90692052201cc0071a5a344406a400980120994133857f0046001c69680b08047030c086842f01e5002606382d30c16002406d80198282030a004c0c705a6182c0588019010212140638b7f05a6182c058801901860ad4280824b0b0a114c656800108960c840048039004619e420b840b083619ba00cc5b9068e07a2004c4d709b2006410a8bc104b604a406182bf051600242718c508163006c0584089810e022440240c788c60bac1a382050556338c17382d5019e035205cc509029d02d606d8141024902c605680d51a2202c405f40a58a1221c203fc5090ec501d603f802c80ab015400a405189a201442298b9e80e703e444c405d8a1214343bd405781820c7a026c0b906aa005201ec057002900ce1a9810f002900960278c5480430bc400a400f81c200160d1800506c601d40028d11001d005609d8147002a008424680250066017406d8141007a23c448388f88043005401980a500420abc2198d0b0186338c668812e8043029401088cd014a16bc4674021804a00cc02e829f01de03b4010889300ce1e8a010c02500660174077844707fa01cc0b982ab004201346748905040214243d188b107320552010c03300ba0a7c01280ed088e0fec47880ef00e62f5c2f785f1004218743138905026a065c0908561092a2f7c32b818a814b029415a8014814b02d403980a50b5e01cc05a803300ba0094052828511f502963d188f9120a0094019805d01e209b41518893014a06cc45840b581520054687803300ba00944838565009a01cc48288fd00ff142403f4073804a00cc02e8073120e209a039c015086602d4012803300ba23c46858822804b00540128073019212340638818819300540398433128e00942f085ed0fe6233a063c015056a01ce00a80250bc217b403983d701ae031c40c814107da232a063c5e10bda01cc1eb80d701b6031c133811a818f158c0644073817a031c154826700e601342ba82110b1209841098c20818f009446785af119901ce06d81650bc100962f085ed00e6031c01280bd01af08cc06b402580e6044406b80c7002a050403980bd006608640618227010617843118613024201346668ce30556048c2d78893004a22c2091c015044e07241dc4111818e01cc41385af01ad031e03985e10bda00542468d0b018e2094064c3ed1045031e3f980d680e701cc026801508a600cc02e829f0432179430f8197026a048c2a8803702a2058c16a8227028233440618145159208ec08880c9039e031c25d41518bca187c019805d053e065c10785e10c4617b416383e9047e054443041658bda24d40b1cd0d105101ce00a821904ca15d42c485850936343c672807282af01a40c0413d82720eda08dc585018e162a019c01508c6058c0ab8d11027a10fc668800701ae0134016856b003e046c1568b691996334c693836f1706059414882d305d2182c063803304ce152c69a8157055a038c20881b909760fb442d416580fe2cd440784eb104d)) (q (ReplayFast.packedGroup 6 0x2d4006802100260144065801100360354096804f179e00946638b9f09ae040c2c480d3049a31dc00584bb06e2023a006c403001a04dc07d8ac9157e009c000400d8042004c02880cb016a00343198c09173e3154049847708d6159c6838421171203c412881d1007e2b82010c01301960084018800d173e2e8400a831e8063100c09b80fb157e004c0658cc7004f040c01e40218026032c0618abf009e2f3c6638b9f002b135c2c040138026005401080c9004e34cc017c0c3157d009e0658011002603a42bc857b159200e408240218196004400a83ed004d0056078801315c6032c008801301d210342bd80cd00420054698802b80d6014c1bb402181d215f4064822b00e60dda00ac001081a100c0658011002603a42bd83cd060e15f457480cd003a04f400a8117087230bc0304015802a01ac01580a28027032c05a8403081a006c06a802f002603c4010834f04a6093c1d080910aba00ca010c0b501960044201840d1592031c2b18c5d0b160d2406c401381e200bc06580b50036020401b812d01aa00740098ac900420d3c129824f0afe04ac00f803301c2012410581d103ba022a017c02f006e032c05a80d5003600c40788013803a004c31d858104a6162a018c02f006e02d406580d500361044201834d003a19cc01e81370062300c01f8209069e2c3a01ec0cb016a021201bc0cb016a006c08c81f9014100be0658105016a032c06a8d31081a100c01b83d1080603f407d8ac9005e094c1278032806f34c42068243019602d406a801b0c4200dc1bb812b051100de698840d0486094c09580338196004400f83dd15f60314583401386922f32000c0130002028200ac15900bd004e0198001002600dc01e8015009a09a40648376802b082400a803f81fe010201ec03f007a0e9a026c221024100de019803f04ce09941d38055006d004e019803f009a0e9c1b580e7002501360198104808303bc092403f8066000402684cd198e160430d80ed158100ce0658001015a00ca013c0950b6e009a019c3a70065000602a857f000203640594037807a027c03f40018afe0294087813b006e010401f8000814b15fc035811302760102018c0a501c60adc01881368167004401b80bc807b040c01e408d811a2bf2051c0a300da014c43340a380da16bc029886880e72b7c0af8ae8807700ec2d7807280ff029c39f87550ec61d4c03f80f281070d0c04140a181a2035c595409d80f602f2033c00502521cea02dc7c910d201a43b1403b80b600ec01480670fe900ee02d8029112d00ce026803b0065025648985bd11d901de1ab844f071201dc32a4063885a018a046c15b02be2d32045c0971552043458b404981c230f40894041893202cc26d80e1045900fe002806d09d21cea01ac0050115002e10580490411000e01687fc8003000408e80010222167c00080030176041c06c80b08007035c0fc803515b90006001800105f6046a001c0dd0ec9000600180d1007e002c00080a301da2d841b28041198e2bca020c9b5019610741ef8af28003002c00180d1007e26d43b28601000202540fc400b81a22d6c6488af08007034401f89b500060e9c0768b5880070274065800b0082000c0008baf05ea11ac18583c1011900fe5348a3f093a00fa04ac09506ca0282005c00b17a100560688015169500ee01d80a1013900ee5e6830b061a11ac01d803281bb0374078413b819602b605180ac81bb037405183a68117022c397405982ae191c32685ed0bd6016209cc391073201b209ac3b10269003e1f2800e81ef03dc007413598a6003a04ac095001d027e04f800e808f011c007405180a2003a004c009001d00e601c800e819b033400740418082003a046c08d001d01be037800e826705740074131891a003a094cd35001d049e282800e80f701ec007407180e2003a089cc59001d041e0f4800e8207121400741019022003a07cc83d001d00de01b800e81eb089c00740eb8282003a073c301001d038667f800e81bf332c00740dd99a2003a06dcccf001d033e676800e8197114c00740bb885e003a05ac455001d02b622f800e814b10d400740a38862003a050c5b9001d0246007842f024d020e1a5800e80eb003c208840908bd01862928aec80430d44010404b89622ba2021c065019500ae0348a8c8027036405e400781c234b42318d11000e0354156801305d20b4c04b8aa101422b82009c055074a344400380d50026014c0158cd502261404575402b83b20e3400380d50026332c03280991a6a2bb4221814d015602442d780608027003c0158d2b08422e242318d270026012a015c00701c233542498b9b05a2026403d8453005a03546988aed00a60fb405240278b5e23aa002c0230056342c01380050056343c0538d0b01d6338c15580cf00ea16bc02140758056342c06780eb000a118c1c68d0f014e333c22183bb00da10ac03a87c100b60b3c2c783570a1211741ed83d90ca5018e2f4859a808701f4280807315162a3c00480d88057008c02180630efa01b42158027000a123467887430f2200ac0534063808603ac061806d19c63394155807d019e140454581530b5e016a021c0a90192008c013c78f0b5e1e42011c08300da010c6858023000a333c206842f04ce009c62e4023816a0014217823d085603ac16380ad0b5e1e1c3b3813100c6) (q (ReplayFast.packedGroup 5 0x1401480a2800b000c006800100e20024003812901d6027400283ed0e69002600180db000604a400682670186001c132812e800f000c094800d04ce0024061800100e2001c03d8cd500fa00ec54440078006003400782d5127204c4000812904ce00240618071000e02645688a890016026a007c003001a00040388129001e00d40298088801f000c04b800d0002026409482670012030c0388265001e01140098a9f0172026c0348a8080270264061805d153d003e001800d0252099c017800980060034000812700122e54007857b06860402004c0030762049c05d800d04ce00040948009074204d42bd8082801b2b24006800915c50046001807a801b033c00180ac800f000c0948006801701a4029800d00b5001e03380050b5e1cf2001c0cb0016000c05e82af19c6032c001802d017a032405f80c3016a04ba001c0cb001602d4001801b01aa338c1328c611591000e001800b04ca2b8a001c0070006032c078838d01b200740368011003e2e0c2848aec802302d4001856b07ba16a42d580770e85001e06c800715c6002c0048ac8800f002c1328267002202d400580cb01aa2afc00380c2802302d400580cb04ca035413380f1003a000c68580a3157e001c029813d151a01a4006c5af0f8d000e05a80030e9a032c00580a7001a1e4446d80d907da17bc08187b50c9201b40118d0b0e7a1f0402180de801b000c00580a919c633941328d110f0e0a5415587c10e7a1dc400284eb0206018c2a881088007002c2078399002600440018015015e019402980d907da037c43880f700b5000e065800d000500560f681fd0016004466a88488023005406580b5002e0354570800b000e004200bc00b1a22005c008c3990026021c02980110f91005e666800a802b07f408f4013816a005a008c44303b22f0c055400d8196100c05e80b10726139c02c890a8017032c05a8403081a004c028800d00220054000802101aa04b40278115004a0d3c604824d03360f442d6800b117e0d0c2ae8139011a0dda010c013001a00540008403081a03c41a183cd00260054000800d002203c41a183bb0aba15ec00f804b00d62ba45728053189a067a00ac013019602d40918ae28023003400980cb080610342618765068a2e7c1e6804f0afe2b8a006c00d0022008400980cb002a2b2402b80c1173e2e8426b8586802b02d400680110042004c0658001069e2afc0608b9f17420052010c0c90026014406580b5026602dc08a8ae3000208ac0788347021500460068013019602d40088133016e08bc08a8ae28023003406580b50022006c1a780811591004655f822f15c5003600680c3157e) (ReplayFast.packedGroup 1 0x110056000c094800d000209941338071000e002407280f501f20b54098896f00ea01bc0f1828f0492011c03c80191512))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18523 : (runProg 6 (evenMask 217) (s18523,get4 s18523 0) p18523).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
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
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h4 h12 h39 h44 h56 h64 h68 h72 h80 h84 h103 h108 h120 h124 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u11 := (R u44 (R u12 (R u4 Z574 4) 12) 44)
  have u10 := (R u44 (R u12 (R u4 Z580 4) 12) 44)
  have u16 := (R u44 (R u12 (R u4 Z583 4) 12) 44)
  have u28 := (R u44 (R u12 (R u4 Z585 4) 12) 44)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s18523 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5186 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1229,Z6462,Z1229,Z1229⟩,(R u45 Z2312 45),Z3496⟩,⟨⟨(R Z299 u72 72),Z5426,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1489 93),(R Z6884 u10 10),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2517 113),Z3881⟩,⟨⟨Z722,Z5781,Z722,Z722⟩,⟨Z1736,(R (R Z7409 u16 16) u80 80),Z1736,Z1736⟩,(R Z2784 u120 120),(R Z4510 u127 127)⟩,⟨⟨Z1119,(R Z6212 u10 10),Z1119,Z1119⟩,(R u39 Z1987 39),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R Z4832 u72 72)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5263,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1332 u10 10),(R Z6504 u28 28),(R Z1332 u10 10),(R Z1332 u10 10)⟩,(R u45 Z2333 45),Z3568⟩,⟨⟨(R u4 Z359 4),Z5501,(R u4 Z359 4),(R u4 Z359 4)⟩,⟨(R u29 Z1507 29),(R (R (R Z7053 u11 11) u16 16) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2553 113),(R Z4026 u72 72)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6036 u10 10),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1814 u103 103),(R (R (R Z7442 u16 16) u28 28) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u56 Z2843 56),(R Z4672 u127 127)⟩,⟨⟨Z1146,(R Z6278 u11 11),Z1146,Z1146⟩,(R u56 Z2047 56),(R Z3206 u128 128),(R Z4863 u72 72)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5329 u84 84),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z1383 u11 11) u28 28),Z6554,(R (R Z1383 u11 11) u28 28),(R (R Z1383 u11 11) u28 28)⟩,(R u109 Z2365 109),Z3644⟩,⟨⟨(R Z507 u76 76),(R Z5580 u127 127),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1556 29),(R (R Z7180 u10 10) u11 11),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2603 113),(R Z4188 u127 127)⟩,⟨⟨Z960,Z6088,Z960,Z960⟩,⟨(R u44 (R u4 Z1838 4) 44),(R Z7518 u28 28),(R u44 (R u4 Z1838 4) 44),(R u44 (R u4 Z1838 4) 44)⟩,(R u56 Z2863 56),(R Z4771 u72 72)⟩,⟨⟨Z1180,(R (R Z6343 u16 16) u80 80),Z1180,Z1180⟩,Z2170,(R u64 (R u56 Z3284 56) 64),(R (R Z4903 u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5381 u84 84) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1440,Z6616,Z1440,Z1440⟩,(R (R Z2485 u80 80) u128 128),Z3765⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5715,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1643,(R (R (R Z7295 u11 11) u16 16) u80 80),Z1643,Z1643⟩,(R u113 Z2714 113),(R Z4306 u84 84)⟩,⟨⟨(R u4 Z1008 4),Z6154,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨Z1943,Z7803,Z1943,Z1943⟩,(R u124 Z2987 124),(R (R Z4797 u72 72) u84 84)⟩,⟨⟨(R u56 Z1205 56),Z6416,(R u56 Z1205 56),(R u56 Z1205 56)⟩,Z2235,Z3451,Z5142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5202 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z6474,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,(R u109 Z2316 109),Z3506⟩,⟨⟨(R u39 Z310 39),Z5454,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u93 Z1493 93),(R (R (R Z6902 u10 10) u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2525 49),(R Z3978 u72 72)⟩,⟨⟨(R (R Z747 u11 11) u16 16),(R Z5801 u127 127),(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,⟨Z1755,(R (R Z7415 u16 16) u80 80),Z1755,Z1755⟩,(R u56 (R u39 Z2795 39) 56),(R Z4550 u127 127)⟩,⟨⟨Z1131,(R Z6220 u10 10),Z1131,Z1131⟩,(R u39 Z1998 39),(R (R u124 (R Z3103 u108 108) 124) u128 128),(R Z4839 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5276 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1344,(R Z6518 u28 28),Z1344,Z1344⟩,(R u45 Z2337 45),Z3577⟩,⟨⟨(R u4 Z372 4),Z5527,(R u4 Z372 4),(R u4 Z372 4)⟩,⟨(R u93 Z1527 93),(R (R Z7070 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2557 113),(R Z4042 u72 72)⟩,⟨⟨Z907,Z6050,Z907,Z907⟩,⟨(R u4 Z1822 4),(R (R Z7453 u16 16) u80 80),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u56 Z2847 56),(R Z4706 u127 127)⟩,⟨⟨Z1158,(R (R Z6302 u16 16) u80 80),Z1158,Z1158⟩,(R (R (R Z2080 u72 72) u103 103) u120 120),(R u64 Z3216 64),(R Z4871 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5339 u84 84) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1389,Z6572,Z1389,Z1389⟩,(R u45 Z2394 45),Z3672⟩,⟨⟨(R Z511 u76 76),Z5603,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1566 29),(R (R (R (R Z7191 u10 10) u16 16) u28 28) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2613 113),Z4230⟩,⟨⟨(R Z985 u84 84),(R Z6106 u11 11),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1856,Z7599,Z1856,Z1856⟩,(R u113 Z2928 113),(R Z4779 u72 72)⟩,⟨⟨Z1184,(R Z6358 u28 28),Z1184,Z1184⟩,Z2180,Z3337,(R (R Z5087 u84 84) u127 127)⟩⟩,⟨⟨⟨Z262,(R (R Z5389 u84 84) u127 127),Z262,Z262⟩,⟨(R (R Z1460 u76 76) u84 84),Z6656,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,(R u49 Z2505 49),Z3799⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5724 u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R (R Z7301 u11 11) u16 16) u80 80),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R u56 Z2748 56),Z4334⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z6176 u10 10) u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1961,Z2999,(R Z4804 u72 72)⟩,⟨⟨Z1209,Z6428,Z1209,Z1209⟩,(R Z2239 u108 108),Z3456,Z5150⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5217,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1281 93),Z6482,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2320 109),Z3533⟩,⟨⟨(R Z347 u72 72),Z5468,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1498 93),(R (R Z6934 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2529 49),(R (R Z3988 u72 72) u84 84)⟩,⟨⟨(R Z771 u80 80),(R Z5842 u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1762,(R (R Z7424 u16 16) u80 80),Z1762,Z1762⟩,(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z4588 u127 127)⟩,⟨⟨Z1135,(R Z6246 u11 11),Z1135,Z1135⟩,(R u56 (R u39 Z2033 39) 56),(R u109 (R u93 Z3141 93) 109),(R (R Z4848 u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5306 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1351,Z6534,Z1351,Z1351⟩,(R u109 Z2357 109),Z3613⟩,⟨⟨(R u65 Z441 65),Z5549,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1531 93),(R (R Z7078 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2577 49),(R Z4126 u84 84)⟩,⟨⟨(R Z931 u84 84),Z6062,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u4 Z1828 4),(R (R Z7466 u16 16) u80 80),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u56 Z2852 56),(R Z4754 u72 72)⟩,⟨⟨Z1167,(R (R Z6316 u16 16) u80 80),Z1167,Z1167⟩,(R u109 Z2110 109),(R u64 Z3267 64),(R Z4884 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5363 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1395,Z6584,Z1395,Z1395⟩,(R u45 Z2398 45),Z3682⟩,⟨⟨(R Z559 u76 76),Z5653,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1580 93),(R (R (R Z7198 u10 10) u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2617 113),(R Z4254 u84 84)⟩,⟨⟨(R u4 Z992 4),(R Z6126 u28 28),(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z7693 u28 28),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,Z2946,(R (R Z4785 u72 72) u84 84)⟩,⟨⟨Z1197,Z6386,Z1197,Z1197⟩,(R Z2185 u108 108),Z3357,Z5097⟩⟩,⟨⟨⟨Z281,(R (R Z5402 u84 84) u127 127),Z281,Z281⟩,⟨(R u29 Z1474 29),Z6664,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2509 113),Z3847⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z5745,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7357 u11 11),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2768,(R Z4366 u127 127)⟩,⟨⟨Z1091,(R Z6188 u10 10),Z1091,Z1091⟩,Z1969,(R u124 Z3033 124),(R (R Z4812 u72 72) u127 127)⟩,⟨⟨Z1213,Z6436,Z1213,Z1213⟩,(R u44 (R u12 Z2251 12) 44),Z3463,(R Z5156 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5237,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1307,(R Z6494 u28 28),Z1307,Z1307⟩,(R u109 Z2325 109),Z3542⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z5480 u127 127),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1502 29),(R (R Z6944 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2549 113),(R Z4008 u72 72)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5907,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1799,(R (R Z7431 u16 16) u80 80),Z1799,Z1799⟩,(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z4620 u127 127)⟩,⟨⟨Z1140,(R Z6262 u11 11),Z1140,Z1140⟩,(R u56 (R u39 Z2040 39) 56),(R u64 Z3169 64),(R Z4854 u72 72)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z5318 u84 84),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1357,Z6546,Z1357,Z1357⟩,(R u109 Z2361 109),Z3633⟩,⟨⟨Z495,Z5567,Z495,Z495⟩,⟨(R u93 Z1535 93),Z7141,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2588 49),Z4162⟩,⟨⟨Z936,Z6078,Z936,Z936⟩,⟨(R u44 (R u4 Z1833 4) 44),(R (R Z7484 u16 16) u80 80),(R u44 (R u4 Z1833 4) 44),(R u44 (R u4 Z1833 4) 44)⟩,(R u64 (R u56 Z2857 56) 64),(R Z4763 u72 72)⟩,⟨⟨Z1175,(R (R Z6336 u16 16) u80 80),Z1175,Z1175⟩,Z2133,(R u64 Z3274 64),(R Z4892 u72 72)⟩⟩,⟨⟨⟨(R u4 Z164 4),(R Z5373 u84 84),(R u4 Z164 4),(R u4 Z164 4)⟩,⟨Z1407,Z6608,Z1407,Z1407⟩,Z2435,Z3738⟩,⟨⟨(R Z563 u76 76),(R Z5671 u127 127),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1591 93),(R Z7223 u10 10),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u124 Z2668 124),(R Z4280 u84 84)⟩,⟨⟨(R u4 Z999 4),Z6138,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R Z1920 u103 103),Z7743,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u124 Z2976 124),(R (R Z4789 u72 72) u84 84)⟩,⟨⟨Z1201,(R Z6408 u28 28),Z1201,Z1201⟩,(R u44 Z2191 44),Z3393,(R Z5114 u127 127)⟩⟩,⟨⟨⟨(R Z295 u72 72),(R Z5410 u84 84),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1485 93),Z6676,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2513 113),Z3875⟩,⟨⟨(R Z718 u80 80),Z5772,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7400 u16 16) u28 28) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2780,(R Z4420 u127 127)⟩,⟨⟨Z1114,(R Z6200 u10 10),Z1114,Z1114⟩,Z1974,(R u124 Z3080 124),(R Z4824 u72 72)⟩,⟨⟨Z1218,Z6454,Z1218,Z1218⟩,(R (R u44 Z2263 44) u60 60),Z3488,Z5173⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5192 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z6464,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,(R u109 Z2313 109),Z3498⟩,⟨⟨Z300,Z5438,Z300,Z300⟩,⟨(R u93 Z1490 93),(R (R Z6886 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2519 113),Z3883⟩,⟨⟨Z724,(R Z5782 u127 127),Z724,Z724⟩,⟨Z1737,(R (R Z7411 u16 16) u80 80),Z1737,Z1737⟩,Z2785,Z4516⟩,⟨⟨Z1121,(R Z6214 u10 10),Z1121,Z1121⟩,(R u39 Z1989 39),(R (R u124 Z3100 124) u128 128),(R Z4833 u72 72)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5270,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z1333 u10 10) u28 28),(R Z6510 u28 28),(R (R Z1333 u10 10) u28 28),(R (R Z1333 u10 10) u28 28)⟩,(R u45 Z2334 45),Z3572⟩,⟨⟨(R u4 Z360 4),(R Z5502 u127 127),(R u4 Z360 4),(R u4 Z360 4)⟩,⟨(R u29 Z1508 29),(R Z7056 u11 11),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2554 113),(R Z4028 u72 72)⟩,⟨⟨Z883,(R (R Z6042 u16 16) u80 80),Z883,Z883⟩,⟨(R Z1817 u103 103),(R (R Z7444 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u56 Z2844 56),(R Z4690 u127 127)⟩,⟨⟨Z1148,(R Z6286 u11 11),Z1148,Z1148⟩,(R u56 Z2050 56),(R Z3207 u128 128),(R Z4866 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5330 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1384 u11 11) u28 28),Z6556,(R (R Z1384 u11 11) u28 28),(R (R Z1384 u11 11) u28 28)⟩,Z2382,Z3649⟩,⟨⟨(R Z508 u76 76),(R Z5586 u127 127),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1557 29),(R (R (R Z7188 u10 10) u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2604 113),Z4200⟩,⟨⟨Z980,Z6090,Z980,Z980⟩,⟨Z1845,(R Z7519 u28 28),Z1845,Z1845⟩,(R u49 Z2895 49),(R Z4772 u72 72)⟩,⟨⟨Z1181,(R (R Z6344 u16 16) u80 80),Z1181,Z1181⟩,Z2171,Z3318,Z5068⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5383 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u124 Z1443 124),Z6620,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R (R (R Z2486 u80 80) u108 108) u128 128),Z3767⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5716 u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1653 u80 80),(R (R (R (R Z7296 u11 11) u16 16) u28 28) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u113 Z2719 113),(R Z4308 u84 84)⟩,⟨⟨Z1042,Z6156,Z1042,Z1042⟩,Z1948,(R u124 Z2988 124),(R (R (R Z4798 u72 72) u84 84) u127 127)⟩,⟨⟨Z1206,Z6418,Z1206,Z1206⟩,(R Z2236 u108 108),Z3452,Z5143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5203 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z6476,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,(R u109 Z2317 109),Z3527⟩,⟨⟨(R u39 Z320 39),Z5458,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1494 93),(R Z6912 u10 10),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2526 49),(R Z3982 u72 72)⟩,⟨⟨(R Z748 u16 16),(R Z5806 u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1759,(R (R Z7417 u16 16) u80 80),Z1759,Z1759⟩,(R u56 Z2796 56),(R Z4552 u127 127)⟩,⟨⟨Z1132,(R (R (R Z6234 u11 11) u16 16) u80 80),Z1132,Z1132⟩,(R u39 Z2001 39),(R (R u124 (R Z3104 u108 108) 124) u128 128),(R Z4843 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5297 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1347,(R Z6520 u28 28),Z1347,Z1347⟩,(R u45 Z2338 45),Z3589⟩,⟨⟨(R Z377 u16 16),Z5536,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1528 93),(R (R (R Z7071 u16 16) u28 28) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2558 113),(R Z4044 u72 72)⟩,⟨⟨Z908,Z6054,Z908,Z908⟩,⟨(R u4 Z1825 4),(R (R Z7455 u16 16) u80 80),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u64 (R u56 Z2849 56) 64),(R Z4730 u127 127)⟩,⟨⟨Z1160,(R (R (R Z6306 u16 16) u28 28) u80 80),Z1160,Z1160⟩,(R (R (R Z2081 u72 72) u103 103) u120 120),(R u64 Z3218 64),(R Z4874 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5342 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1391,Z6578,Z1391,Z1391⟩,(R u45 Z2395 45),Z3675⟩,⟨⟨Z550,Z5610,Z550,Z550⟩,⟨(R u29 Z1567 29),(R (R (R Z7192 u10 10) u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2614 113),Z4246⟩,⟨⟨(R Z986 u84 84),Z6114,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1865 u108 108),Z7646,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u113 Z2934 113),(R Z4782 u72 72)⟩,⟨⟨Z1193,Z6362,Z1193,Z1193⟩,Z2182,Z3339,Z5091⟩⟩,⟨⟨⟨Z263,(R Z5397 u84 84),Z263,Z263⟩,⟨(R u29 Z1468 29),Z6658,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2506 113),Z3823⟩,⟨⟨Z671,Z5736,Z671,Z671⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R (R Z7302 u11 11) u16 16) u80 80),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R u56 Z2749 56),Z4336⟩,⟨⟨(R u93 Z1077 93),(R Z6178 u10 10),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1962,Z3018,(R Z4807 u72 72)⟩,⟨⟨(R u56 Z1210 56),Z6430,(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R Z2240 u108 108),Z3458,Z5151⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5230,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1286 93),Z6484,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2321 109),Z3536⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5471,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1499 93),(R (R (R Z6935 u16 16) u28 28) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2530 49),(R Z3992 u72 72)⟩,⟨⟨(R Z773 u80 80),(R Z5852 u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1763,(R (R Z7425 u16 16) u80 80),Z1763,Z1763⟩,(R (R Z2835 u120 120) u127 127),Z4594⟩,⟨⟨Z1136,(R (R Z6250 u11 11) u28 28),Z1136,Z1136⟩,(R u39 Z2034 39),(R u109 (R u93 Z3150 93) 109),(R Z4849 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5312 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1353,Z6536,Z1353,Z1353⟩,(R u109 Z2358 109),Z3615⟩,⟨⟨(R u65 Z446 65),(R Z5550 u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1532 93),(R (R Z7080 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2578 49),Z4132⟩,⟨⟨(R Z932 u84 84),Z6068,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1830,(R (R Z7477 u16 16) u80 80),Z1830,Z1830⟩,(R u56 Z2853 56),(R Z4755 u72 72)⟩,⟨⟨Z1170,(R (R Z6326 u16 16) u80 80),Z1170,Z1170⟩,(R u109 Z2115 109),(R u64 Z3268 64),(R Z4887 u72 72)⟩⟩,⟨⟨⟨(R u12 (R u4 Z158 4) 12),(R Z5368 u84 84),(R u12 (R u4 Z158 4) 12),(R u12 (R u4 Z158 4) 12)⟩,⟨Z1396,Z6586,Z1396,Z1396⟩,(R u109 Z2409 109),Z3684⟩,⟨⟨(R Z560 u76 76),Z5663,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1581 93),(R (R (R Z7199 u10 10) u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2628,(R Z4260 u84 84)⟩,⟨⟨Z993,Z6130,Z993,Z993⟩,⟨(R (R Z1869 u68 68) u108 108),Z7735,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,Z2965,(R (R Z4786 u72 72) u84 84)⟩,⟨⟨Z1198,Z6402,Z1198,Z1198⟩,(R Z2186 u108 108),Z3359,Z5100⟩⟩,⟨⟨⟨Z290,(R Z5403 u84 84),Z290,Z290⟩,⟨(R u29 Z1477 29),Z6666,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2510 113),Z3861⟩,⟨⟨(R Z696 u10 10),(R Z5746 u127 127),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7383 u11 11),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2769,Z4382⟩,⟨⟨Z1095,(R (R Z6190 u10 10) u28 28),Z1095,Z1095⟩,Z1970,(R u124 Z3034 124),(R Z4815 u72 72)⟩,⟨⟨(R u56 Z1214 56),Z6444,(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R u44 (R u12 Z2255 12) 44),Z3464,Z5160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5248,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1328 u10 10) u28 28),(R Z6498 u28 28),(R (R Z1328 u10 10) u28 28),(R (R Z1328 u10 10) u28 28)⟩,(R u109 Z2326 109),Z3543⟩,⟨⟨(R Z352 u103 103),Z5489,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1503 29),Z6954,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2550 113),(R Z4012 u72 72)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5939,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1811,(R (R Z7432 u16 16) u80 80),Z1811,Z1811⟩,(R (R Z2839 u103 103) u127 127),Z4652⟩,⟨⟨Z1142,(R Z6270 u11 11),Z1142,Z1142⟩,(R u56 Z2044 56),Z3183,(R Z4857 u72 72)⟩⟩,⟨⟨⟨Z88,(R Z5322 u84 84),Z88,Z88⟩,⟨Z1359,Z6548,Z1359,Z1359⟩,(R u109 Z2362 109),Z3639⟩,⟨⟨Z504,(R Z5571 u127 127),Z504,Z504⟩,⟨(R u93 Z1536 93),Z7148,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2589 49),Z4166⟩,⟨⟨Z941,Z6080,Z941,Z941⟩,⟨(R u4 Z1834 4),(R (R Z7486 u16 16) u80 80),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u64 (R u56 Z2858 56) 64),(R Z4766 u72 72)⟩,⟨⟨Z1177,(R (R Z6338 u16 16) u80 80),Z1177,Z1177⟩,Z2136,(R u64 (R u56 Z3278 56) 64),(R (R Z4893 u72 72) u127 127)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5375 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1408,Z6610,Z1408,Z1408⟩,(R u64 (R u44 Z2452 44) 64),Z3741⟩,⟨⟨Z564,Z5700,Z564,Z564⟩,⟨(R u93 Z1593 93),(R (R Z7244 u10 10) u28 28),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R (R Z2677 u84 84) u120 120),(R Z4286 u84 84)⟩,⟨⟨(R u4 Z1001 4),Z6146,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1924,Z7754,Z1924,Z1924⟩,(R u124 Z2983 124),(R (R Z4792 u72 72) u84 84)⟩,⟨⟨Z1202,Z6410,Z1202,Z1202⟩,(R u44 Z2192 44),Z3395,Z5121⟩⟩,⟨⟨⟨(R Z296 u72 72),(R (R Z5411 u84 84) u127 127),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1486 93),Z6680,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2514 113),Z3876⟩,⟨⟨(R Z719 u80 80),(R Z5773 u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1712,(R (R Z7402 u16 16) u80 80),Z1712,Z1712⟩,(R Z2781 u120 120),Z4434⟩,⟨⟨Z1116,(R Z6202 u10 10),Z1116,Z1116⟩,Z1975,(R u124 Z3082 124),(R (R Z4825 u72 72) u127 127)⟩,⟨⟨(R u56 Z1219 56),Z6456,(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u45 Z2297 45),Z3489,(R Z5177 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5194 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z6470,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,(R u109 Z2314 109),Z3500⟩,⟨⟨Z308,Z5444,Z308,Z308⟩,⟨(R u93 Z1491 93),Z6889,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2521 113),Z3884⟩,⟨⟨(R (R Z745 u11 11) u16 16),(R Z5788 u127 127),(R (R Z745 u11 11) u16 16),(R (R Z745 u11 11) u16 16)⟩,⟨Z1749,(R (R (R Z7412 u16 16) u28 28) u80 80),Z1749,Z1749⟩,(R Z2786 u120 120),Z4532⟩,⟨⟨Z1122,(R Z6216 u10 10),Z1122,Z1122⟩,(R u39 Z1994 39),(R (R u124 (R Z3101 u108 108) 124) u128 128),(R Z4836 u72 72)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5271,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1335,(R Z6512 u28 28),Z1335,Z1335⟩,(R u45 Z2335 45),Z3574⟩,⟨⟨(R u4 Z365 4),(R Z5508 u127 127),(R u4 Z365 4),(R u4 Z365 4)⟩,⟨(R u29 Z1509 29),(R (R Z7057 u11 11) u28 28),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2555 113),(R Z4030 u72 72)⟩,⟨⟨Z894,(R (R Z6044 u16 16) u80 80),Z894,Z894⟩,⟨Z1818,(R (R Z7445 u16 16) u80 80),Z1818,Z1818⟩,(R u64 (R u56 Z2845 56) 64),(R Z4692 u127 127)⟩,⟨⟨Z1154,(R (R Z6294 u16 16) u80 80),Z1154,Z1154⟩,Z2067,(R Z3208 u128 128),(R (R Z4867 u72 72) u127 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5334 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1385 u11 11) u28 28),Z6560,(R (R Z1385 u11 11) u28 28),(R (R Z1385 u11 11) u28 28)⟩,(R u45 Z2386 45),Z3651⟩,⟨⟨(R Z509 u76 76),Z5598,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1564 29),(R (R (R Z7189 u10 10) u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2605 113),Z4216⟩,⟨⟨(R Z983 u84 84),Z6094,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1847,Z7570,Z1847,Z1847⟩,(R u49 Z2902 49),(R Z4777 u72 72)⟩,⟨⟨Z1182,Z6350,Z1182,Z1182⟩,Z2172,Z3328,(R Z5083 u84 84)⟩⟩,⟨⟨⟨Z247,(R Z5385 u84 84),Z247,Z247⟩,⟨(R u124 Z1446 124),Z6624,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R (R (R Z2487 u80 80) u108 108) u128 128),Z3793⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5719,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1654 u128 128),(R (R (R Z7297 u11 11) u16 16) u80 80),(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2731,(R (R Z4310 u84 84) u127 127)⟩,⟨⟨(R u29 Z1044 29),Z6162,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1951,Z2991,(R Z4799 u72 72)⟩,⟨⟨Z1207,Z6420,Z1207,Z1207⟩,(R Z2237 u108 108),Z3454,Z5146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5207 u84 84) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1254,Z6478,Z1254,Z1254⟩,(R u109 Z2318 109),Z3530⟩,⟨⟨Z340,Z5459,Z340,Z340⟩,⟨(R u93 Z1496 93),(R (R (R Z6917 u11 11) u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2527 49),(R Z3984 u72 72)⟩,⟨⟨(R Z750 u11 11),(R Z5810 u127 127),(R Z750 u11 11),(R Z750 u11 11)⟩,⟨Z1760,(R (R Z7421 u16 16) u80 80),Z1760,Z1760⟩,(R u56 (R u39 Z2797 39) 56),Z4556⟩,⟨⟨Z1133,(R Z6238 u11 11),Z1133,Z1133⟩,Z2030,(R u45 (R u29 Z3115 29) 45),(R Z4844 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5302 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1348,(R Z6524 u28 28),Z1348,Z1348⟩,(R u45 Z2339 45),Z3591⟩,⟨⟨(R u65 Z434 65),Z5537,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1529 93),(R (R Z7074 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,Z2575,(R (R Z4046 u72 72) u127 127)⟩,⟨⟨Z927,Z6056,Z927,Z927⟩,⟨(R u44 Z1826 44),(R (R Z7459 u16 16) u80 80),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u56 Z2850 56),(R Z4732 u127 127)⟩,⟨⟨Z1165,(R (R Z6310 u16 16) u80 80),Z1165,Z1165⟩,(R (R Z2082 u72 72) u120 120),Z3237,(R (R Z4875 u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5347 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1392,Z6580,Z1392,Z1392⟩,(R u45 (R u39 Z2396 39) 45),Z3679⟩,⟨⟨Z551,Z5615,Z551,Z551⟩,⟨(R u29 Z1568 29),(R (R (R Z7194 u10 10) u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2615 113),(R Z4250 u127 127)⟩,⟨⟨Z988,Z6118,Z988,Z988⟩,⟨(R (R Z1866 u68 68) u108 108),Z7661,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,(R u113 Z2939 113),(R (R Z4783 u72 72) u127 127)⟩,⟨⟨Z1195,Z6378,Z1195,Z1195⟩,(R Z2183 u108 108),Z3351,Z5095⟩⟩,⟨⟨⟨Z267,(R Z5398 u84 84),Z267,Z267⟩,⟨(R u29 Z1470 29),Z6660,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2507 113),Z3829⟩,⟨⟨(R (R Z692 u10 10) u16 16),(R Z5737 u127 127),(R (R Z692 u10 10) u16 16),(R (R Z692 u10 10) u16 16)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R (R Z7303 u11 11) u16 16) u80 80),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R u56 Z2750 56),Z4342⟩,⟨⟨(R u93 Z1082 93),(R Z6182 u10 10),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1963,(R u124 Z3028 124),(R Z4808 u72 72)⟩,⟨⟨(R u56 Z1211 56),Z6432,(R u56 Z1211 56),(R u56 Z1211 56)⟩,(R u44 (R u12 Z2246 12) 44),Z3460,Z5152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5233,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1293 93),Z6486,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2323 109),Z3538⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5476,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1500,(R (R Z6938 u16 16) u80 80),Z1500,Z1500⟩,(R u49 Z2531 49),(R Z3996 u72 72)⟩,⟨⟨(R Z774 u80 80),(R Z5862 u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1765,(R (R Z7428 u16 16) u80 80),Z1765,Z1765⟩,(R (R Z2836 u103 103) u120 120),Z4616⟩,⟨⟨Z1137,(R (R Z6252 u11 11) u28 28),Z1137,Z1137⟩,(R u56 (R u39 Z2038 39) 56),(R u109 (R u93 Z3151 93) 109),(R Z4850 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5313 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1355,Z6538,Z1355,Z1355⟩,(R u109 Z2359 109),Z3620⟩,⟨⟨Z455,Z5554,Z455,Z455⟩,⟨(R u93 Z1533 93),(R Z7096 u28 28),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2579 49),Z4134⟩,⟨⟨(R Z933 u84 84),Z6070,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u4 Z1831 4),(R (R Z7479 u16 16) u80 80),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u64 (R u56 Z2855 56) 64),(R Z4761 u72 72)⟩,⟨⟨Z1172,(R (R Z6330 u16 16) u80 80),Z1172,Z1172⟩,(R u109 Z2116 109),(R u64 (R u56 Z3272 56) 64),(R (R Z4888 u72 72) u127 127)⟩⟩,⟨⟨⟨(R u12 (R u4 Z159 4) 12),(R Z5371 u84 84),(R u12 (R u4 Z159 4) 12),(R u12 (R u4 Z159 4) 12)⟩,⟨Z1402,Z6588,Z1402,Z1402⟩,(R u109 Z2412 109),Z3688⟩,⟨⟨(R Z561 u76 76),Z5667,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1582 93),(R (R (R Z7200 u10 10) u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R Z2652 u60 60),(R Z4272 u84 84)⟩,⟨⟨(R u4 Z995 4),Z6132,(R u4 Z995 4),(R u4 Z995 4)⟩,⟨(R (R Z1870 u68 68) u108 108),Z7736,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,(R Z2972 u60 60),(R (R Z4787 u72 72) u84 84)⟩,⟨⟨Z1199,Z6404,Z1199,Z1199⟩,(R Z2188 u108 108),Z3373,(R Z5101 u127 127)⟩⟩,⟨⟨⟨Z293,(R Z5406 u84 84),Z293,Z293⟩,⟨(R u29 Z1483 29),Z6668,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2511 113),Z3866⟩,⟨⟨Z714,(R Z5752 u127 127),Z714,Z714⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7398 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2777,Z4414⟩,⟨⟨Z1107,(R (R Z6192 u10 10) u28 28),Z1107,Z1107⟩,Z1971,(R u124 Z3035 124),(R Z4820 u72 72)⟩,⟨⟨Z1215,(R Z6450 u28 28),Z1215,Z1215⟩,(R u44 (R u12 Z2257 12) 44),Z3465,Z5163⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5253,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1329 u28 28),(R Z6500 u28 28),(R Z1329 u28 28),(R Z1329 u28 28)⟩,(R u109 Z2328 109),Z3564⟩,⟨⟨(R u4 Z354 4),(R Z5493 u127 127),(R u4 Z354 4),(R u4 Z354 4)⟩,⟨(R u29 Z1505 29),Z6974,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2551 113),(R Z4016 u72 72)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6030,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1812 u103 103),(R (R (R Z7436 u16 16) u28 28) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u56 Z2841 56),Z4656⟩,⟨⟨Z1143,(R Z6272 u11 11),Z1143,Z1143⟩,Z2045,Z3201,(R (R Z4858 u72 72) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5325 u84 84),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1360,Z6550,Z1360,Z1360⟩,(R u109 Z2363 109),Z3641⟩,⟨⟨Z505,(R Z5576 u127 127),Z505,Z505⟩,⟨(R u29 Z1554 29),Z7168,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2591 49),Z4182⟩,⟨⟨Z957,Z6082,Z957,Z957⟩,⟨(R u44 (R u4 Z1836 4) 44),(R Z7512 u28 28),(R u44 (R u4 Z1836 4) 44),(R u44 (R u4 Z1836 4) 44)⟩,(R u56 Z2859 56),(R (R Z4767 u72 72) u127 127)⟩,⟨⟨Z1178,(R (R Z6341 u16 16) u80 80),Z1178,Z1178⟩,(R u44 Z2139 44),(R u64 (R u56 Z3279 56) 64),(R Z4896 u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5377 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1409,Z6612,Z1409,Z1409⟩,(R (R Z2483 u80 80) u108 108),Z3756⟩,⟨⟨Z618,(R Z5701 u127 127),Z618,Z618⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z7260 u10 10),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,(R u49 Z2682 49),(R Z4288 u84 84)⟩,⟨⟨Z1002,Z6148,Z1002,Z1002⟩,⟨Z1936,Z7770,Z1936,Z1936⟩,(R u124 Z2984 124),(R (R Z4793 u72 72) u84 84)⟩,⟨⟨Z1203,Z6412,Z1203,Z1203⟩,(R u44 Z2197 44),Z3397,Z5128⟩⟩,⟨⟨⟨(R Z297 u72 72),(R (R Z5417 u84 84) u127 127),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1487 93),Z6692,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2515 113),Z3878⟩,⟨⟨(R Z720 u80 80),Z5777,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1730,(R (R Z7403 u16 16) u80 80),Z1730,Z1730⟩,(R Z2782 u120 120),Z4442⟩,⟨⟨Z1117,(R Z6204 u10 10),Z1117,Z1117⟩,(R u39 Z1983 39),(R u124 Z3087 124),(R Z4826 u72 72)⟩,⟨⟨(R u56 Z1220 56),Z6458,(R u56 Z1220 56),(R u56 Z1220 56)⟩,(R u45 Z2299 45),Z3493,(R Z5182 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z5201 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1251 u72 72) u120 120),Z6472,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,(R u109 Z2315 109),Z3505⟩,⟨⟨(R u39 Z309 39),Z5449,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u93 Z1492 93),Z6893,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2524 49),Z3885⟩,⟨⟨(R (R Z746 u11 11) u16 16),Z5797,(R (R Z746 u11 11) u16 16),(R (R Z746 u11 11) u16 16)⟩,⟨Z1752,(R (R Z7414 u16 16) u80 80),Z1752,Z1752⟩,Z2787,Z4546⟩,⟨⟨Z1125,(R Z6218 u10 10),Z1125,Z1125⟩,(R u39 Z1996 39),(R u124 (R Z3102 u108 108) 124),(R (R Z4837 u72 72) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5275,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1343,(R Z6516 u28 28),Z1343,Z1343⟩,(R u45 Z2336 45),Z3575⟩,⟨⟨(R u4 Z366 4),Z5522,(R u4 Z366 4),(R u4 Z366 4)⟩,⟨(R u29 Z1510 29),(R (R Z7069 u16 16) u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2556 113),(R Z4032 u72 72)⟩,⟨⟨Z906,Z6046,Z906,Z906⟩,⟨(R u44 Z1820 44),(R (R Z7451 u16 16) u80 80),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u56 Z2846 56),Z4702⟩,⟨⟨Z1155,(R (R Z6298 u16 16) u80 80),Z1155,Z1155⟩,(R (R (R Z2079 u72 72) u103 103) u120 120),Z3209,(R Z4869 u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5335 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1388,Z6570,Z1388,Z1388⟩,(R u45 (R u39 Z2393 39) 45),Z3671⟩,⟨⟨Z510,Z5602,Z510,Z510⟩,⟨(R u29 Z1565 29),(R (R (R Z7190 u10 10) u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2612 113),Z4226⟩,⟨⟨(R Z984 u84 84),(R Z6102 u10 10),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1850,(R Z7584 u28 28),Z1850,Z1850⟩,(R u113 Z2921 113),(R Z4778 u72 72)⟩,⟨⟨Z1183,Z6354,Z1183,Z1183⟩,Z2179,Z3335,(R Z5086 u84 84)⟩⟩,⟨⟨⟨Z261,(R Z5388 u84 84),Z261,Z261⟩,⟨(R u124 Z1452 124),Z6654,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u49 Z2490 49),Z3794⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5720,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R (R Z7298 u11 11) u16 16) u80 80),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,Z2734,(R (R Z4312 u84 84) u127 127)⟩,⟨⟨(R u93 Z1070 93),(R (R Z6170 u10 10) u11 11),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1954,Z2997,(R Z4802 u72 72)⟩,⟨⟨(R u56 Z1208 56),Z6426,(R u56 Z1208 56),(R u56 Z1208 56)⟩,(R Z2238 u108 108),Z3455,(R Z5147 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5212,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1255 29),Z6480,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2319 109),Z3531⟩,⟨⟨Z343,(R Z5463 u127 127),Z343,Z343⟩,⟨(R u93 Z1497 93),(R Z6927 u11 11),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2528 49),(R (R Z3986 u72 72) u84 84)⟩,⟨⟨Z768,(R Z5816 u127 127),Z768,Z768⟩,⟨Z1761,(R (R (R Z7423 u16 16) u28 28) u80 80),Z1761,Z1761⟩,(R u39 Z2807 39),Z4584⟩,⟨⟨Z1134,(R Z6242 u11 11),Z1134,Z1134⟩,(R u39 Z2032 39),(R u45 (R u29 Z3121 29) 45),(R Z4847 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5305,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1349,(R Z6528 u28 28),Z1349,Z1349⟩,(R u109 Z2356 109),Z3594⟩,⟨⟨(R u65 Z440 65),(R Z5541 u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1530 93),(R (R Z7076 u16 16) u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2576 49),(R (R Z4048 u72 72) u127 127)⟩,⟨⟨(R Z930 u84 84),(R Z6058 u28 28),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u44 (R u4 Z1827 4) 44),(R (R Z7464 u16 16) u80 80),(R u44 (R u4 Z1827 4) 44),(R u44 (R u4 Z1827 4) 44)⟩,(R u64 (R u56 Z2851 56) 64),(R Z4751 u72 72)⟩,⟨⟨Z1166,(R (R Z6314 u16 16) u80 80),Z1166,Z1166⟩,(R u45 Z2084 45),(R u64 (R u56 Z3266 56) 64),(R Z4883 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5358 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1394,Z6582,Z1394,Z1394⟩,(R u45 (R u39 Z2397 39) 45),Z3680⟩,⟨⟨Z555,(R Z5616 u127 127),Z555,Z555⟩,⟨(R u29 Z1569 29),(R (R (R Z7197 u10 10) u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2616 113),(R Z4252 u127 127)⟩,⟨⟨Z990,Z6122,Z990,Z990⟩,⟨(R Z1867 u68 68),(R Z7692 u28 28),(R Z1867 u68 68),(R Z1867 u68 68)⟩,Z2942,(R (R Z4784 u72 72) u84 84)⟩,⟨⟨Z1196,Z6382,Z1196,Z1196⟩,(R Z2184 u108 108),Z3352,Z5096⟩⟩,⟨⟨⟨Z270,(R Z5401 u84 84),Z270,Z270⟩,⟨(R u29 Z1473 29),Z6662,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2508 113),Z3830⟩,⟨⟨(R (R Z693 u10 10) u16 16),(R Z5742 u127 127),(R (R Z693 u10 10) u16 16),(R (R Z693 u10 10) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7305 u11 11) u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2754,Z4362⟩,⟨⟨(R u93 Z1083 93),(R Z6186 u10 10),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1966,(R u124 Z3029 124),(R Z4811 u72 72)⟩,⟨⟨Z1212,Z6434,Z1212,Z1212⟩,(R u44 (R u12 Z2249 12) 44),Z3462,Z5155⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5234 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1304,Z6488,Z1304,Z1304⟩,(R u109 Z2324 109),Z3540⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5479,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1501 29),(R (R Z6942 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2532 49),(R Z3998 u72 72)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5868 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1789,(R (R Z7430 u16 16) u80 80),Z1789,Z1789⟩,(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z4618 u127 127)⟩,⟨⟨Z1138,(R Z6258 u11 11),Z1138,Z1138⟩,(R u39 Z2039 39),Z3158,(R Z4853 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5316 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1356,Z6540,Z1356,Z1356⟩,(R u109 Z2360 109),Z3632⟩,⟨⟨Z491,(R Z5558 u127 127),Z491,Z491⟩,⟨(R u93 Z1534 93),Z7110,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2587 49),Z4156⟩,⟨⟨Z934,Z6072,Z934,Z934⟩,⟨(R u44 Z1832 44),(R (R Z7481 u16 16) u80 80),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u56 Z2856 56),(R Z4762 u72 72)⟩,⟨⟨Z1173,(R (R Z6334 u16 16) u80 80),Z1173,Z1173⟩,(R u109 Z2122 109),(R u64 (R u56 Z3273 56) 64),(R Z4889 u72 72)⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),(R (R Z5372 u84 84) u127 127),(R u12 (R u4 Z161 4) 12),(R u12 (R u4 Z161 4) 12)⟩,⟨Z1406,Z6606,Z1406,Z1406⟩,(R u109 Z2421 109),Z3726⟩,⟨⟨(R Z562 u76 76),Z5670,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1590 93),(R Z7210 u10 10),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u124 Z2662 124),(R Z4274 u84 84)⟩,⟨⟨Z996,Z6134,Z996,Z996⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7742,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u124 Z2973 124),(R (R Z4788 u72 72) u84 84)⟩,⟨⟨Z1200,(R Z6406 u28 28),Z1200,Z1200⟩,Z2189,Z3392,Z5110⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R Z5407 u84 84) u127 127),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1484 93),Z6674,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2512 113),Z3868⟩,⟨⟨Z715,Z5769,Z715,Z715⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7399 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2778,(R Z4418 u127 127)⟩,⟨⟨Z1108,(R Z6194 u10 10),Z1108,Z1108⟩,Z1972,(R Z3051 u127 127),(R Z4821 u72 72)⟩,⟨⟨(R u56 Z1217 56),(R Z6452 u28 28),(R u56 Z1217 56),(R u56 Z1217 56)⟩,(R u44 (R u12 Z2260 12) 44),Z3467,(R Z5164 u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5262,Z35,Z35⟩,⟨(R (R Z1330 u10 10) u28 28),(R Z6502 u28 28),(R (R Z1330 u10 10) u28 28),(R (R Z1330 u10 10) u28 28)⟩,Z2329,Z3566⟩,⟨⟨Z356,(R Z5498 u127 127),Z356,Z356⟩,⟨(R u29 Z1506 29),(R Z7049 u10 10),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2552 113),(R Z4022 u72 72)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6034 u10 10),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1813 u103 103),(R (R (R Z7440 u16 16) u28 28) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u64 (R u56 Z2842 56) 64),Z4666⟩,⟨⟨Z1145,(R Z6276 u11 11),Z1145,Z1145⟩,(R u56 Z2046 56),(R Z3205 u128 128),(R Z4859 u72 72)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5326 u84 84) u127 127),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z1381 u11 11) u28 28),Z6552,(R (R Z1381 u11 11) u28 28),(R (R Z1381 u11 11) u28 28)⟩,(R u109 Z2364 109),Z3642⟩,⟨⟨(R Z506 u76 76),Z5579,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1555 29),(R (R (R (R Z7173 u10 10) u11 11) u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2602 113),(R Z4186 u127 127)⟩,⟨⟨Z959,Z6086,Z959,Z959⟩,⟨(R u4 Z1837 4),(R Z7517 u28 28),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u64 (R u56 Z2860 56) 64),(R (R Z4768 u72 72) u84 84)⟩,⟨⟨Z1179,(R (R Z6342 u16 16) u80 80),Z1179,Z1179⟩,(R u44 Z2150 44),(R u64 Z3280 64),(R (R Z4897 u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5380 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1412,Z6614,Z1412,Z1412⟩,(R (R (R Z2484 u80 80) u108 108) u128 128),Z3763⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5708,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1637,(R (R (R Z7293 u11 11) u16 16) u80 80),Z1637,Z1637⟩,(R u113 Z2708 113),(R Z4292 u84 84)⟩,⟨⟨(R u4 Z1005 4),Z6150,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1937,Z7782,Z1937,Z1937⟩,(R u124 Z2985 124),(R (R Z4794 u72 72) u84 84)⟩,⟨⟨Z1204,Z6414,Z1204,Z1204⟩,Z2230,Z3399,Z5138⟩⟩,⟨⟨⟨Z298,Z5420,Z298,Z298⟩,⟨(R u93 Z1488 93),Z6696,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2516 113),Z3880⟩,⟨⟨(R Z721 u80 80),(R Z5778 u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1735,(R (R Z7405 u16 16) u80 80),Z1735,Z1735⟩,(R Z2783 u120 120),Z4446⟩,⟨⟨Z1118,(R Z6210 u10 10),Z1118,Z1118⟩,(R u39 Z1984 39),(R u124 Z3093 124),(R Z4831 u72 72)⟩,⟨⟨(R u56 Z1221 56),Z6460,(R u56 Z1221 56),(R u56 Z1221 56)⟩,(R u45 Z2303 45),Z3495,Z5185⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18523 ok18523)
