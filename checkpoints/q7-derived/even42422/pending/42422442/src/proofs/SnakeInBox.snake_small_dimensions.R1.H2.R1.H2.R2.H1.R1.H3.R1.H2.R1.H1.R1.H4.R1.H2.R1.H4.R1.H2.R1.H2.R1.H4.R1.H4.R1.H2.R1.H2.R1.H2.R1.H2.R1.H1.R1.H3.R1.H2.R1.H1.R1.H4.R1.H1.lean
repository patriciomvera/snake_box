import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s36732 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 7969822183543728963604) (lf 57349)) (node (lf 237593) (lf 139646433132611) (lf 1153056760107286632) (lf 237593)) (node (lf 4228309039) (lf 7896071254737473241142) (lf 4228309039) (lf 4228309039)) (node (lf 6510321741) (lf 1130534361642156102) (lf 6510321741) (lf 6510321741))) (node (node (lf 7305658333200028598407) (lf 3391803) (lf 9076897045045469675542) (lf 7305658333200028598407)) (node (lf 11745452171) (lf 7527172381168909221904) (lf 11745452171) (lf 11745452171)) (node (lf 40136939708425) (lf 139652339056726) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 8707493781512778776584) (lf 16443613413) (lf 16443613413))) (node (node (lf 3154239499) (lf 3309935) (lf 8707691956389057855526) (lf 3154239499)) (node (lf 12282388627) (lf 139648178307096) (lf 12282388627) (lf 12282388627)) (node (lf 130305886822541) (lf 1130511268139532302) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994217999302828) (lf 1071931485487497224) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 5838921751) (lf 918823944650850332) (lf 1098986069003206724) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 8264961094718503436332) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881991) (lf 828753601303609382) (lf 122610110881991) (lf 122610110881991)) (node (lf 69826975031351) (lf 1153049057351761932) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1335435) (lf 3260687) (lf 9003056024455457079316) (lf 1335435)) (node (lf 10625756967207180632080) (lf 6420151563962208682000) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 141300197744825) (lf 7896107289032050409536) (lf 141300197744825) (lf 141300197744825)) (node (lf 17114603743) (lf 17181139024) (lf 17114603743) (lf 17114603743))) (node (node (lf 7379382255801213173892) (lf 3342661) (lf 8707691955289546227748) (lf 7379382255801213173892)) (node (lf 12684992653) (lf 8855446040869469945872) (lf 12684992653) (lf 12684992653)) (node (lf 57730333745161) (lf 1130512367248523272) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040927463) (lf 8559955857719852957704) (lf 16040927463) (lf 16040927463))) (node (node (lf 5435957263) (lf 3187075) (lf 1153049059096592422) (lf 5435957263)) (node (lf 101716973740181) (lf 7527082315773431414812) (lf 101716973740181) (lf 101716973740181)) (node (lf 130856783495310) (lf 828747553519894548) (lf 130856783495310) (lf 130856783495310)) (node (lf 17114718383) (lf 1153056753664835592) (lf 17114718383) (lf 17114718383))) (node (node (lf 1677910037) (lf 963864884028997667) (lf 1153055658179723332) (lf 1677910037)) (node (lf 101717107974297) (lf 131952938975276) (lf 101717107974297) (lf 101717107974297)) (node (lf 48934106603593) (lf 1098969578946330662) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986913337) (lf 9002749776382260445198) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 9463472261) (lf 3277089) (lf 1153011674626949142) (lf 9463472261)) (node (lf 1026915284114751620) (lf 702640712344371216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 46734412161093) (lf 139650862661696) (lf 46734412161093) (lf 46734412161093)) (node (lf 876645) (lf 1062977065811017832) (lf 876645) (lf 876645))) (node (node (lf 24740152582155) (lf 3178833) (lf 8707755005684329529380) (lf 24740152582155)) (node (lf 12819226791) (lf 8855220865286147522584) (lf 12819226791) (lf 12819226791)) (node (lf 8560262138234951729288) (lf 1130481581190922252) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789404873) (lf 1153011673687425032) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14161191059) (lf 878307490117713936) (lf 9002902921859335503928) (lf 14161191059)) (node (lf 1499191) (lf 8855301932278463594524) (lf 1499191) (lf 1499191)) (node (lf 12396716473473078722576) (lf 828747553654112278) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 17248952559) (lf 738667310071709708) (lf 17248952559) (lf 17248952559))) (node (node (lf 84122774184073) (lf 918841539252813888) (lf 1153051260267364422) (lf 84122774184073)) (node (lf 1548459) (lf 117659421818926) (lf 1548459) (lf 1548459)) (node (lf 123709622509721) (lf 1130533261190987832) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056427) (lf 8560172033800502018062) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1543626759) (lf 3506477) (lf 1153030366324899862) (lf 1543626759)) (node (lf 7046750245) (lf 7084360451406527102992) (lf 7046750245) (lf 7046750245)) (node (lf 12027664485213765386246) (lf 1008918473160163404) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1990819) (lf 1099009161364930670) (lf 1990819) (lf 1990819))) (node (node (lf 95117487743109) (lf 3391835) (lf 9076770951952484466724) (lf 95117487743109)) (node (lf 16174817453) (lf 7896107267041817853976) (lf 16174817453) (lf 16174817453)) (node (lf 51132727140421) (lf 1130531059214909452) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941613) (lf 882780299124572168) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840616371656237060) (lf 783715955561054232) (lf 9076843020541638803512) (lf 83418980840616371656237060)) (node (lf 105015777091735) (lf 1144000075715477532) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400518164) (lf 882795697320525860) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852679253) (lf 8707691942095406694412) (lf 7852679253) (lf 7852679253))) (node (node (lf 1269907) (lf 13422362691) (lf 140753998102608) (lf 1269907)) (node (lf 4362575901) (lf 8265042163909842763828) (lf 4362575901) (lf 4362575901)) (node (lf 1810643) (lf 1130534361507938372) (lf 1810643) (lf 1810643)) (node (lf 141304358904001) (lf 9076861011850404134926) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 286739) (lf 3547567) (lf 7305793440084505690132) (lf 286739)) (node (lf 204817) (lf 1144031961552699427) (lf 1153055660864077932) (lf 204817)) (node (lf 8523341871) (lf 8265042165009354391606) (lf 8523341871) (lf 8523341871)) (node (lf 6241755165) (lf 140754334302278) (lf 6241755165) (lf 6241755165))) (node (node (lf 1677860873) (lf 3350935) (lf 747687703466000420) (lf 1677860873)) (node (lf 59926403915789) (lf 8855337954478412857360) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745223) (lf 139654083887216) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547813) (lf 6124958618387998687240) (lf 16443547813) (lf 16443547813))) (node (node (lf 96216999387271) (lf 3441009) (lf 8560172046994641551398) (lf 96216999387271)) (node (lf 31339638579237) (lf 8264916049926136627228) (lf 31339638579237) (lf 31339638579237)) (node (lf 1062962225558880396) (lf 1044920335231418382) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13503584177088541573222) (lf 8707836055084459556872) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 100615582834823) (lf 1008895937198424092) (lf 8707836088069808390212) (lf 100615582834823)) (node (lf 4362543159) (lf 8265042159511796252716) (lf 4362543159) (lf 4362543159)) (node (lf 119311441649815) (lf 1130511269750145062) (lf 119311441649815) (lf 119311441649815)) (node (lf 135805995245751) (lf 6051198666989325418510) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 7158066364012550996100) (lf 3277077) (lf 1153051256911921172) (lf 7158066364012550996100)) (node (lf 417827) (lf 7379382255796850196496) (lf 417827) (lf 417827)) (node (lf 17248559293) (lf 918839882737614912) (lf 17248559293) (lf 17248559293)) (node (lf 1843297) (lf 1130531064315183192) (lf 1843297) (lf 1843297))) (node (node (lf 900803498022609028) (lf 3260743) (lf 7305793448880598712356) (lf 900803498022609028)) (node (lf 130303739076749) (lf 139647641436176) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147973) (lf 1130522262853320712) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 7969669054559328321544) (lf 16577847527) (lf 16577847527))) (node (node (lf 5435957257) (lf 3383707) (lf 1153056755678101542) (lf 5435957257)) (node (lf 103916265447573) (lf 7379517370382741323804) (lf 103916265447573) (lf 103916265447573)) (node (lf 44535388905489) (lf 972858891627593748) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856946257) (lf 8559928838321111941132) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3825410071) (lf 1144021519279570988) (lf 1098987168514834502) (lf 3825410071)) (node (lf 105565532897460) (lf 98967723868206) (lf 105565532897460) (lf 105565532897460)) (node (lf 5973401673) (lf 140754334040102) (lf 5973401673) (lf 5973401673)) (node (lf 7852597337) (lf 7231871352502177021966) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 10000375941) (lf 3162407) (lf 8707691947592964833302) (lf 10000375941)) (node (lf 3691372583) (lf 85771570872336) (lf 3691372583) (lf 3691372583)) (node (lf 125907840344261) (lf 112163608428616) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 1099005862830047336) (lf 1925349) (lf 1925349))) (node (node (lf 42334217707533) (lf 3375445) (lf 1153030367264423972) (lf 42334217707533)) (node (lf 16040583343) (lf 8264952076524132401176) (lf 16040583343) (lf 16040583343)) (node (lf 7181279307) (lf 738675560435449868) (lf 7181279307) (lf 7181279307)) (node (lf 1080992019110461640) (lf 8560036922513145774088) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1220629) (lf 107212048072720) (lf 1062950674377605176) (lf 1220629)) (node (lf 30239992635415) (lf 8265042150715703230492) (lf 30239992635415) (lf 30239992635415)) (node (lf 16309215443) (lf 1044920335768289302) (lf 16309215443) (lf 16309215443)) (node (lf 17248952553) (lf 8781388846397831544844) (lf 17248952553) (lf 17248952553))) (node (node (lf 119307280507017) (lf 1008913531800387648) (lf 1108004263508508752) (lf 119307280507017)) (node (lf 1564843) (lf 131953073193006) (lf 1564843) (lf 1564843)) (node (lf 123159866687640) (lf 140754334187576) (lf 123159866687640) (lf 123159866687640)) (node (lf 14093884496544365527102) (lf 7969885230639977381902) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4764917767) (lf 3375413) (lf 140747555340310) (lf 4764917767)) (node (lf 3825508361) (lf 7379517363785671557136) (lf 3825508361) (lf 3825508361)) (node (lf 14430052551) (lf 123158993305676) (lf 14430052551) (lf 14430052551)) (node (lf 7852597349) (lf 140753863925876) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552868493) (lf 3375457) (lf 9003056033251550101540) (lf 112711552868493)) (node (lf 131954281660588) (lf 918817892505059352) (lf 131954281660588) (lf 131954281660588)) (node (lf 59928551661581) (lf 1107970729880502284) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429734148749317144652) (lf 9002893888271801679880) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 86321931657349) (lf 963853888912908312) (lf 1153051259327840312) (lf 86321931657349)) (node (lf 135802102669463) (lf 9371909845535072895004) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254343) (lf 90168208523300) (lf 65426915254343) (lf 65426915254343)) (node (lf 134706416615604) (lf 8560172032700990390284) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10478164998020038557708) (lf 1080976073842098252) (lf 1153049062452035672) (lf 10478164998020038557708)) (node (lf 12953559221) (lf 8265060178308352278580) (lf 12953559221) (lf 12953559221)) (node (lf 1827027) (lf 1107993270875504708) (lf 1827027) (lf 1827027)) (node (lf 141304291786944) (lf 7969669061156398088212) (lf 141304291786944) (lf 141304291786944))))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 1153029266679037972) (lf 1204357)) (node (lf 794641) (lf 15033983072) (lf 794641) (lf 794641)) (node (lf 17114341567) (lf 112162400469046) (lf 17114341567) (lf 17114341567)) (node (lf 6510338135) (lf 138004279394384) (lf 6510338135) (lf 6510338135))) (node (node (lf 84122371432583) (lf 3473729) (lf 9002758795676143108132) (lf 84122371432583)) (node (lf 11068532865973856059404) (lf 112159850332176) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729796874309) (lf 1130481580922486792) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 5534689829625983565832) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745222791) (lf 3252619) (lf 1044926379995037734) (lf 11745222791)) (node (lf 64325255864341) (lf 6715398554930970476572) (lf 64325255864341) (lf 64325255864341)) (node (lf 16040681671) (lf 1071941932995690510) (lf 16040681671) (lf 16040681671)) (node (lf 16175194343) (lf 9003056017858387312648) (lf 16175194343) (lf 16175194343))) (node (node (lf 118209782145159) (lf 10940022812) (lf 8707908145663846449220) (lf 118209782145159)) (node (lf 3825639449) (lf 112161729380396) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571270) (lf 972868789379727398) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805189939383) (lf 6789140487533087719438) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 2483101701) (lf 3473693) (lf 7305649325995941199894) (lf 2483101701)) (node (lf 1466531) (lf 8264825971336519286800) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 963875879145603136) (lf 581699) (lf 581699)) (node (lf 141302345474265) (lf 1071975468972752984) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 9597722763) (lf 3424585) (lf 8707745998485074772004) (lf 9597722763)) (node (lf 11142112669538808283150) (lf 7895909108658213191704) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128106595147913) (lf 1130533257969762312) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 1153003977105915912) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956873) (lf 3506559) (lf 8560172056890246201400) (lf 9731956873)) (node (lf 134702591025301) (lf 8264961085922410414108) (lf 134702591025301) (lf 134702591025301)) (node (lf 62128917192777) (lf 1062934734143586324) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792662171728) (lf 666609716033650700) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1677893641) (lf 98966985932852) (lf 8707836089169320017990) (lf 1677893641)) (node (lf 499763) (lf 7527136368864564609070) (lf 499763) (lf 499763)) (node (lf 5973385289) (lf 1130512370469748792) (lf 5973385289) (lf 5973385289)) (node (lf 1693418338862825560) (lf 1153012773601722382) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 13221666949) (lf 3326247) (lf 1153022669743390742) (lf 13221666949)) (node (lf 127005875364007) (lf 94567664025616) (lf 127005875364007) (lf 127005875364007)) (node (lf 918844288368394372) (lf 13422461000) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925351) (lf 140753058881640) (lf 1925351) (lf 1925351))) (node (node (lf 81000833945388945089052676) (lf 3539285) (lf 1071946878650286116) (lf 81000833945388945089052676)) (node (lf 8781505959233624260750) (lf 100065759117336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13758980235) (lf 1130504670935449612) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 7231952413996934955016) (lf 1925227) (lf 1925227))) (node (node (lf 46731190542357) (lf 1080971122617221136) (lf 8560262128882793775160) (lf 46731190542357)) (node (lf 93696104730989123407855654) (lf 8265060165114212745244) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327403610181) (lf 1107970730551590934) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896691) (lf 747674509326467084) (lf 16577896691) (lf 16577896691))) (node (node (lf 119309428007061) (lf 12885450816) (lf 1099005860212703312) (lf 119309428007061)) (node (lf 1466523) (lf 819754093865517108) (lf 1466523) (lf 1466523)) (node (lf 778333) (lf 138001863278660) (lf 778333) (lf 778333)) (node (lf 141304358887615) (lf 1044913185855504398) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 11208302727) (lf 3522869) (lf 8707908120375079010326) (lf 11208302727)) (node (lf 1333096278577676296) (lf 8855256889685120040976) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 15503909063) (lf 14362001492) (lf 15503909063) (lf 15503909063)) (node (lf 7315693637) (lf 5460866824533992112136) (lf 7315693637) (lf 7315693637))) (node (node (lf 6346382602072256233604) (lf 3490145) (lf 9003074047650059616292) (lf 6346382602072256233604)) (node (lf 131954281644176) (lf 963853888913047576) (lf 131954281644176) (lf 131954281644176)) (node (lf 100344827939109294114947084) (lf 698139315632504846) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307900154029) (lf 7969885227341442498568) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 6641530511650192507012) (lf 10200834072) (lf 7969885260326791331908) (lf 6641530511650192507012)) (node (lf 105015642742935) (lf 9372026939125384740892) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151174) (lf 1130531060825522212) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443539636) (lf 1044912086343876620) (lf 16443539636) (lf 16443539636))) (node (node (lf 990878240020267148) (lf 1144026463994478659) (lf 9076897081329353392216) (lf 990878240020267148)) (node (lf 12685058205) (lf 117659824472116) (lf 12685058205) (lf 12685058205)) (node (lf 1728715) (lf 108862053679174) (lf 1728715) (lf 1728715)) (node (lf 3162371) (lf 6125057704176870785044) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204359) (lf 3260685) (lf 1044916484390387732) (lf 1204359)) (node (lf 4362313745) (lf 16107724912) (lf 4362313745) (lf 4362313745)) (node (lf 1144019871287656622) (lf 123157516910646) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 778327) (lf 138005084799056) (lf 778327) (lf 778327))) (node (node (lf 110510650499205) (lf 3195205) (lf 7305739405685070168100) (lf 110510650499205)) (node (lf 15906218155) (lf 1143993478645710864) (lf 15906218155) (lf 15906218155)) (node (lf 57729259970569) (lf 747682759421771784) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 7231790284410349322248) (lf 7449927719) (lf 7449927719))) (node (node (lf 1140973581) (lf 3424633) (lf 8560262118987189125158) (lf 1140973581)) (node (lf 93091568025198314593337364) (lf 8264925057125391384604) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130856783528134) (lf 140754333843470) (lf 130856783528134) (lf 130856783528134)) (node (lf 17114718443) (lf 9076861008551869251592) (lf 17114718443) (lf 17114718443))) (node (node (lf 7896026202252887867526) (lf 1144000075715338268) (lf 1153049061109858372) (lf 7896026202252887867526)) (node (lf 532537) (lf 117659287601196) (lf 532537) (lf 532537)) (node (lf 9076798002144061472918) (lf 1062940781927301158) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1112522164304265398) (lf 7969732108252646506510) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630618117) (lf 3408159) (lf 8707601875600417259542) (lf 4630618117)) (node (lf 99517413499013) (lf 6715317483540607893520) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 117660629778496) (lf 1630403) (lf 1630403)) (node (lf 140752589668572) (lf 1130537661385048152) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 13624270987) (lf 3391821) (lf 1153029267752779812) (lf 13624270987)) (node (lf 11142328850567594819598) (lf 8264916047727113371672) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128107668906121) (lf 1107970729612066824) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584161865) (lf 7969732104954111623176) (lf 7584161865) (lf 7584161865))) (node (node (lf 1543675923) (lf 878296495001272336) (lf 891813886658396216) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 7379562406379015110684) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12396716473473078755400) (lf 140754333892628) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 141303419363565) (lf 6125057699778824273932) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3825410057) (lf 13087703092) (lf 9003056051943247773766) (lf 3825410057)) (node (lf 417835) (lf 918829987132964910) (lf 417835) (lf 417835)) (node (lf 6510288921) (lf 1130522266074546232) (lf 6510288921) (lf 6510288921)) (node (lf 1693417238545760312) (lf 1153022669206519822) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 1006706695) (lf 3375405) (lf 1153029266813255702) (lf 1006706695)) (node (lf 1035927981061849222) (lf 783705505637187600) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630279) (lf 8855446071655795523656) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 1130537662727225452) (lf 1990891) (lf 1990891))) (node (node (lf 95117487743115) (lf 3490135) (lf 8560262117887677497380) (lf 95117487743115)) (node (lf 12953444497) (lf 8265006119719660945432) (lf 12953444497) (lf 12953444497)) (node (lf 1679437) (lf 137998105182220) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 8707691939896383438856) (lf 15906726059) (lf 15906726059))) (node (node (lf 83417800140907063963435012) (lf 1144021517400522768) (lf 9076770962947600744504) (lf 83417800140907063963435012)) (node (lf 101717107957927) (lf 963856087936303132) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632900) (lf 747687708499165220) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880243) (lf 1153012773467504652) (lf 16577880243) (lf 16577880243))) (node (node (lf 972878684850667668) (lf 109956800512067) (lf 1108015258624950352) (lf 972878684850667668)) (node (lf 9224227824150015983770) (lf 864790090139303988) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778315) (lf 1044942876092203076) (lf 778315) (lf 778315)) (node (lf 9445881521099733975230) (lf 8781695092272004923406) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13355835527) (lf 3473719) (lf 9003074039953478221846) (lf 13355835527)) (node (lf 3154485291) (lf 864770298930003984) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 17046683732) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 7231754255613330292744) (lf 15906709733) (lf 15906709733))) (node (node (lf 7527046286980775231620) (lf 3309923) (lf 1153055656032239652) (lf 7527046286980775231620)) (node (lf 7717953587) (lf 117657945423896) (lf 7717953587) (lf 7717953587)) (node (lf 112713566560397) (lf 1130494775464869902) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080994218402152620) (lf 1153030365385375752) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 810733704834072708) (lf 1144003925751349272) (lf 1153030369411907652) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 8264952087519248678956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215052822) (lf 1130537657895387172) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523800679) (lf 8560262104693537964044) (lf 8523800679) (lf 8523800679))) (node (node (lf 188431) (lf 131948912214083) (lf 1153051262549065832) (lf 188431)) (node (lf 4362592311) (lf 131953475846196) (lf 4362592311) (lf 4362592311)) (node (lf 1663131) (lf 1044943975603830854) (lf 1663131) (lf 1663131)) (node (lf 3252619) (lf 738671708118220820) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 8707691946493453205524) (lf 90117)) (node (lf 237585) (lf 1080981565829988419) (lf 9076870070726705397868) (lf 237585)) (node (lf 516151) (lf 8265006136212335362102) (lf 516151) (lf 516151)) (node (lf 6510321693) (lf 1130537660177088582) (lf 6510321693) (lf 6510321693))) (node (node (lf 1122313) (lf 3440955) (lf 6789149506826970382372) (lf 1122313)) (node (lf 15771984011) (lf 900799095949033488) (lf 15771984011) (lf 15771984011)) (node (lf 48933703852103) (lf 131956428636256) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676933) (lf 9076428662987640897544) (lf 15906676933) (lf 15906676933))) (node (node (lf 3154239495) (lf 3342703) (lf 1153022670817132582) (lf 3154239495)) (node (lf 16308953267) (lf 6420241642551826022428) (lf 16308953267) (lf 16308953267)) (node (lf 130306960629901) (lf 85221681266702) (lf 130306960629901) (lf 130306960629901)) (node (lf 1957999) (lf 1107960283043332104) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546404981246148614) (lf 918841536836894748) (lf 1107993268392165444) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 100067101294636) (lf 1515577) (lf 1515577)) (node (lf 135804653084887) (lf 828753599156125734) (lf 135804653084887) (lf 135804653084887)) (node (lf 113039213249465437307715638) (lf 9003074034455920082956) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 1597579) (lf 3457297) (lf 1153049057888632852) (lf 1597579)) (node (lf 303139) (lf 6641512492847125954576) (lf 303139) (lf 303139)) (node (lf 17248559295) (lf 8265042170506912530496) (lf 17248559295) (lf 17248559295)) (node (lf 1827031) (lf 17181925456) (lf 1827031) (lf 1827031))) (node (node (lf 900799099506311300) (lf 3162439) (lf 9002839860469435924516) (lf 900799099506311300)) (node (lf 15906349229) (lf 123154966773776) (lf 15906349229) (lf 15906349229)) (node (lf 99135754527527676485877828) (lf 85221278613512) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577798375) (lf 8707529810309797806088) (lf 16577798375) (lf 16577798375))) (node (node (lf 1140957193) (lf 3219847) (lf 9076861025044543668262) (lf 1140957193)) (node (lf 134702591025331) (lf 810733700471226396) (lf 134702591025331) (lf 134702591025331)) (node (lf 1071978770662473870) (lf 85222083919892) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9372026984762366017710) (lf 6051171644292049518604) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 13745439023113) (lf 11544059948) (lf 972886377069412422) (lf 13745439023113)) (node (lf 106115288719513) (lf 139649520484396) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973401685) (lf 1130537658029604902) (lf 5973401685) (lf 5973401685)) (node (lf 7986815065) (lf 9076536752677232869390) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 10000343173) (lf 3178789) (lf 7231871356900223533078) (lf 10000343173)) (node (lf 1026919682161262724) (lf 7895909104260166680592) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926090784102505085681668) (lf 918844280784126024) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 827459) (lf 1130533264412213352) (lf 827459) (lf 827459))) (node (node (lf 42333143932939) (lf 3211601) (lf 8781541981979301953572) (lf 42333143932939)) (node (lf 11745419407) (lf 95667712540696) (lf 11745419407) (lf 11745419407)) (node (lf 1044953874296258696) (lf 698139315498287116) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132506789388489) (lf 6789149491433807593480) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12013723795) (lf 900827137522073616) (lf 1153030368606601272) (lf 12013723795)) (node (lf 31339772698647) (lf 105563585773596) (lf 31339772698647) (lf 31339772698647)) (node (lf 101553901350691461164236816) (lf 882790749182656534) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 141303419347177) (lf 7969732107153134878732) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 101715094462613) (lf 105564055699520) (lf 1044953867785797712) (lf 101715094462613)) (node (lf 1548443) (lf 8855446057362144362542) (lf 1548443) (lf 1548443)) (node (lf 119311441666201) (lf 1071957876786708536) (lf 119311441666201) (lf 119311441666201)) (node (lf 2089087) (lf 8707745986390446866446) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617368583) (lf 3359023) (lf 1044917583902015510) (lf 2617368583)) (node (lf 3825524745) (lf 810727103401459728) (lf 3825524745) (lf 3825524745)) (node (lf 12027736542807803314182) (lf 1080976068271833164) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8929278100447367282850) (lf 1108016360619688046) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112709673787525) (lf 3440987) (lf 1153040262869221412) (lf 112709673787525)) (node (lf 16174653585) (lf 8265042148516679974936) (lf 16174653585) (lf 16174653585)) (node (lf 59928820162629) (lf 1062934733606715404) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722712109) (lf 7969876220142187741192) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 86321931657363) (lf 864780748853870616) (lf 1153049060304551992) (lf 86321931657363)) (node (lf 135802505339063) (lf 8265105201110486532124) (lf 135802505339063) (lf 135802505339063)) (node (lf 1761367) (lf 891802896575283236) (lf 1761367) (lf 1761367)) (node (lf 7852564565) (lf 1153022669072302092) (lf 7852564565) (lf 7852564565))) (node (node (lf 1269899) (lf 112163272949836) (lf 8707908156658962727000) (lf 1269899)) (node (lf 4094074925) (lf 8855337974269622157364) (lf 4094074925) (lf 4094074925)) (node (lf 1810635) (lf 1098986071620747332) (lf 1810635) (lf 1810635)) (node (lf 141304358772929) (lf 1153051256509267982) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178761) (lf 882786896194338836) (lf 77978150488493595035746308)) (node (lf 532505) (lf 1144031961552699459) (lf 1153056760375722092) (lf 532505)) (node (lf 1040447) (lf 109963377180726) (lf 1040447) (lf 1040447)) (node (lf 15101305037) (lf 118755510911056) (lf 15101305037) (lf 15101305037))) (node (node (lf 4899086345) (lf 3375425) (lf 7969741127546529169444) (lf 4899086345)) (node (lf 11068316684945203691532) (lf 109960827043856) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 48933166964745) (lf 698134917183275016) (lf 48933166964745) (lf 48933166964745)) (node (lf 15369543845) (lf 6789041405042750504968) (lf 15369543845) (lf 15369543845))) (node (node (lf 9731956871) (lf 3457393) (lf 8707745999584586399782) (lf 9731956871)) (node (lf 29140480991253) (lf 8855211860285916020764) (lf 29140480991253) (lf 29140480991253)) (node (lf 1062970472097464460) (lf 1130531059349127182) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110621361578709332567834670) (lf 1153040260990173192) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 118207768879239) (lf 1008913529384468508) (lf 9002983993249698086980) (lf 118207768879239)) (node (lf 466999) (lf 8855337969871575646252) (lf 466999) (lf 466999)) (node (lf 135804250415255) (lf 1130512369261789222) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310323415) (lf 6051207674188580175886) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1089541) (lf 3162391) (lf 6125057705276382412822) (lf 1089541)) (node (lf 1351843) (lf 7526956208386795044880) (lf 1351843) (lf 1351843)) (node (lf 17248559289) (lf 7896125303430559924288) (lf 17248559289) (lf 17248559289)) (node (lf 6510288977) (lf 1062968269717995608) (lf 6510288977) (lf 6510288977))) (node (node (lf 1138699) (lf 3293511) (lf 882795692287361060) (lf 1138699)) (node (lf 8707709974640019669132) (lf 7084252369413516525592) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 110514274869385) (lf 1044920334828765192) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 8707538817509052563464) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389073414974177288) (lf 3408255) (lf 7305793459875714990136) (lf 10035389073414974177288)) (node (lf 134702859493557) (lf 7527091322972686172188) (lf 134702859493557) (lf 134702859493557)) (node (lf 62128917192781) (lf 1130522263658627092) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 1152999579327774732) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5972893719) (lf 819750800632234030) (lf 1107994367903793222) (lf 5972893719)) (node (lf 101717040857240) (lf 7379517380278345973806) (lf 101717040857240) (lf 101717040857240)) (node (lf 5973401625) (lf 882806692436803640) (lf 5973401625) (lf 5973401625)) (node (lf 7852597305) (lf 8560036925811680657422) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 11074117765) (lf 3211559) (lf 8781478923887937257494) (lf 11074117765)) (node (lf 6912598055) (lf 9371648630159615164432) (lf 6912598055) (lf 6912598055)) (node (lf 112713432342661) (lf 963880277192114248) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990885) (lf 1130537662458789992) (lf 1990885) (lf 1990885))) (node (node (lf 24740957888517) (lf 3391829) (lf 972867685371740196) (lf 24740957888517)) (node (lf 16040452239) (lf 98966247473176) (lf 16040452239) (lf 16040452239)) (node (lf 5167996939) (lf 747682759690207244) (lf 5167996939) (lf 5167996939)) (node (lf 128108541542600) (lf 8707610875103090622472) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 46730922074131) (lf 963877532305375248) (lf 1098979471933440056) (lf 46730922074131)) (node (lf 34638307581975) (lf 8855337961075482624028) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134419) (lf 1130531059885998102) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731837160) (lf 9076536751577721241612) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 119309428007063) (lf 1080971125838446656) (lf 140751984590928) (lf 119309428007063)) (node (lf 1564827) (lf 139649654702126) (lf 1564827) (lf 1564827)) (node (lf 119311374549144) (lf 891820488761327684) (lf 119311374549144) (lf 119311374549144)) (node (lf 115457101795695841518534718) (lf 8560181040999756775438) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4765048839) (lf 3391797) (lf 8560262110191096102934) (lf 4765048839)) (node (lf 7046897701) (lf 7527091316375616405520) (lf 7046897701) (lf 7046897701)) (node (lf 15503794375) (lf 9371954907919625748556) (lf 15503794375) (lf 15503794375)) (node (lf 7047258181) (lf 140754334679156) (lf 7047258181) (lf 7047258181))) (node (node (lf 95118293049477) (lf 3408225) (lf 9076843009546522525732) (lf 95118293049477)) (node (lf 131953073684624) (lf 8265060162915189489688) (lf 131953073684624) (lf 131953073684624)) (node (lf 100344827939109294114947140) (lf 1130538755796418572) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016382146554406048989228) (lf 9076680864566774104072) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516339658901) (lf 963877532842246168) (lf 9076897063737167347768) (lf 99516339658901)) (node (lf 100617327796375) (lf 8855446047466539712540) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106488855) (lf 137999715794980) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443654324) (lf 1153029266142167052) (lf 16443654324) (lf 16443654324))) (node (node (lf 103914386137229) (lf 13691543628) (lf 9003074076237361938520) (lf 103914386137229)) (node (lf 12953559213) (lf 112162266251316) (lf 12953559213) (lf 12953559213)) (node (lf 1827019) (lf 1130538759554515012) (lf 1827019) (lf 1827019)) (node (lf 141304291655872) (lf 8707538824106122330132) (lf 141304291655872) (lf 141304291655872))))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 891794095449096212) (lf 1335429)) (node (lf 794689) (lf 1144037461594194016) (lf 794689) (lf 794689)) (node (lf 12819292335) (lf 8265105215404137693238) (lf 12819292335) (lf 12819292335)) (node (lf 8523620447) (lf 129752774836304) (lf 8523620447) (lf 8523620447))) (node (node (lf 110510650499207) (lf 3522881) (lf 9076545771971115532324) (lf 110510650499207)) (node (lf 11068532865973856010252) (lf 9371864802941729341456) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 44535120437257) (lf 698139315229851656) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 6051198663690790535176) (lf 7047274535) (lf 7047274535))) (node (node (lf 783705509597364358) (lf 3309943) (lf 1062940778772955174) (lf 783705509597364358)) (node (lf 64324987297813) (lf 7379481341585722294300) (lf 64324987297813) (lf 64324987297813)) (node (lf 13624729743) (lf 1130534357884059662) (lf 13624729743) (lf 13624729743)) (node (lf 17114734831) (lf 9076842994153359736840) (lf 17114734831) (lf 17114734831))) (node (node (lf 819738705199775878) (lf 10469531676) (lf 8781695121958818873412) (lf 819738705199775878)) (node (lf 466997) (lf 9371864818334892130348) (lf 466997) (lf 466997)) (node (lf 8191327264458147414166) (lf 1130522264866586662) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144050111280365782) (lf 7231862345302922264590) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 4630585349) (lf 3490077) (lf 738672807629848598) (lf 4630585349)) (node (lf 1351717) (lf 83572547584016) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 1008911876090396736) (lf 614467) (lf 614467)) (node (lf 1153045214564942040) (lf 1130534362850115672) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 11476770955) (lf 3457353) (lf 8781532974780047196196) (lf 11476770955)) (node (lf 11142328850567594852390) (lf 8264843990133075312664) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128107668906181) (lf 1130534357481406472) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 6125057697579801018376) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731940489) (lf 3539327) (lf 8707746009480191049784) (lf 9731940489)) (node (lf 103915996881045) (lf 8855256896282189807644) (lf 103915996881045) (lf 103915996881045)) (node (lf 53331750363153) (lf 1098959681194197012) (lf 53331750363153) (lf 53331750363153)) (node (lf 1657386792662138960) (lf 8559955859918876213260) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 3825410069) (lf 963869282075697204) (lf 9002983994349209714758) (lf 3825410069)) (node (lf 499755) (lf 105564793733166) (lf 499755) (lf 499755)) (node (lf 48933972287513) (lf 101165472284728) (lf 48933972287513) (lf 48933972287513)) (node (lf 1693418338862825528) (lf 828740402130911246) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 13221798021) (lf 3375401) (lf 8560172038198548529174) (lf 13221798021)) (node (lf 819750800901554310) (lf 9371720687753653223440) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412634141899923931268) (lf 1144024264971288648) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 140754334580840) (lf 1990887) (lf 1990887))) (node (node (lf 81000834017446539126980612) (lf 3359063) (lf 1098968476817162276) (lf 81000834017446539126980612)) (node (lf 12953444525) (lf 7379562404179991855128) (lf 12953444525) (lf 12953444525)) (node (lf 1925323) (lf 1130511268005314572) (lf 1925323) (lf 1925323)) (node (lf 7449976939) (lf 828737103596027912) (lf 7449976939) (lf 7449976939))) (node (node (lf 46732801155093) (lf 10939924496) (lf 8707836081472738623544) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 8855355975473992138780) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972254741) (lf 1130538756467507222) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662547) (lf 8560036924712169029644) (lf 16443662547) (lf 16443662547))) (node (node (lf 119309428007049) (lf 13087801408) (lf 1108013059601662032) (lf 119309428007049)) (node (lf 2056371) (lf 8264961099116549947444) (lf 2056371) (lf 2056371)) (node (lf 761939) (lf 972885282054144068) (lf 761939) (lf 761939)) (node (lf 140204310388927) (lf 1062927584633421838) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13355786375) (lf 3359031) (lf 8781695096670051434518) (lf 13355786375)) (node (lf 1333122668064718884) (lf 100065222246416) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 14430036103) (lf 1080987063388209236) (lf 14430036103) (lf 14430036103)) (node (lf 7315693605) (lf 6051162634893771505672) (lf 7315693605) (lf 7315693605))) (node (node (lf 7526974222789667537028) (lf 3514795) (lf 9076861023945032040484) (lf 7526974222789667537028)) (node (lf 1466419) (lf 1008889885857841176) (lf 1466419) (lf 1466419)) (node (lf 100344827939107644646129676) (lf 698140415144149006) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057823949) (lf 8560181037701221892104) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 702645114753925252) (lf 10939990040) (lf 8560181070686570725444) (lf 702645114753925252)) (node (lf 135802505322663) (lf 139648446742556) (lf 135802505322663) (lf 135802505322663)) (node (lf 103366625961301253300994070) (lf 1062939682415673380) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2023543) (lf 1062926485121794060) (lf 2023543) (lf 2023543))) (node (node (lf 990895282651873428) (lf 1144026468625399884) (lf 1153055659521900632) (lf 990895282651873428)) (node (lf 12684992669) (lf 8855446060660679245876) (lf 12684992669) (lf 12684992669)) (node (lf 2056403) (lf 138001997496390) (lf 2056403) (lf 2056403)) (node (lf 3187075) (lf 6789140490831622602772) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335431) (lf 3326221) (lf 1098959680724140052) (lf 1335431)) (node (lf 6509797393) (lf 17046986878) (lf 6509797393) (lf 6509797393)) (node (lf 1581121) (lf 9371954895824997842998) (lf 1581121) (lf 1581121)) (node (lf 1040479) (lf 135250333057104) (lf 1040479) (lf 1040479))) (node (node (lf 110511187370117) (lf 3227973) (lf 828752496758816804) (lf 110511187370117)) (node (lf 12684992677) (lf 8265105194513416765456) (lf 12684992677) (lf 12684992677)) (node (lf 57730333810761) (lf 828747552714588168) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798663) (lf 7305577260705321746440) (lf 7986798663) (lf 7986798663))) (node (node (lf 44531361898509) (lf 3449251) (lf 1153040263003439142) (lf 44531361898509)) (node (lf 93091568007182266614972436) (lf 95667980976156) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122059348295822) (lf 698140415546802196) (lf 122059348295822) (lf 122059348295822)) (node (lf 16040943791) (lf 1153051256106614792) (lf 16040943791) (lf 16040943791))) (node (node (lf 963870386017198214) (lf 864785697394393132) (lf 9003074065242245660740) (lf 963870386017198214)) (node (lf 4362543129) (lf 8855446056262632734764) (lf 4362543129) (lf 4362543129)) (node (lf 9076798001593970114710) (lf 1130533259983028262) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144050110474928310) (lf 8560027918612425900046) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 2483200005) (lf 3440927) (lf 8781388851895389683734) (lf 2483200005)) (node (lf 125906229502117) (lf 7084252365015470014480) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 9371909865326282195008) (lf 1663171) (lf 1663171)) (node (lf 140752589668568) (lf 1108004265991782488) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 13624500363) (lf 3440973) (lf 891802891542118436) (lf 13624500363)) (node (lf 11745452199) (lf 94568200896536) (lf 11745452199) (lf 11745452199)) (node (lf 1044953874296258756) (lf 1130538755527983112) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 925801) (lf 8560027915313891016712) (lf 925801) (lf 925801))) (node (node (lf 3422740499) (lf 878297594512916496) (lf 7969885253729721565240) (lf 3422740499)) (node (lf 9002839869819446395028) (lf 7527136358968959959068) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12396644407632368042000) (lf 738675561106538518) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16175194349) (lf 6789140486433576091660) (lf 16175194349) (lf 16175194349))) (node (node (lf 5972893705) (lf 1144014371850010678) (lf 9076843028238220197958) (lf 5972893705)) (node (lf 11585104751533025017898) (lf 8855355985369596788782) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 5973286937) (lf 1044936279022436408) (lf 5973286937) (lf 5973286937)) (node (lf 1040507) (lf 7305793436785970806798) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1543577607) (lf 3391789) (lf 891795194960723990) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 8855220860888101011472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630687899719) (lf 123158724870216) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925315) (lf 1108015261108060268) (lf 1925315) (lf 1925315))) (node (node (lf 95118293049483) (lf 3178841) (lf 8707836070477622345764) (lf 95118293049483)) (node (lf 16174817455) (lf 105563317338136) (lf 16174817455) (lf 16174817455)) (node (lf 44535388921925) (lf 972862741059141644) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943819) (lf 8781478916191355863048) (lf 16040943819) (lf 16040943819))) (node (node (lf 83418980732527781374738436) (lf 734172511369134104) (lf 8707908139066776682552) (lf 83418980732527781374738436)) (node (lf 101717107957911) (lf 1008892084881096732) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762089264516544363790356) (lf 1130494776941264932) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16309182643) (lf 7231952416195958210572) (lf 16309182643) (lf 16309182643))) (node (node (lf 972878684850667656) (lf 963880282359513160) (lf 140753326932048) (lf 972878684850667656)) (node (lf 1548349) (lf 8265006135112823734324) (lf 1548349) (lf 1548349)) (node (lf 680011) (lf 1130531062973005892) (lf 680011) (lf 680011)) (node (lf 9445881521099197104318) (lf 9003056021156922195982) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11208417415) (lf 3506487) (lf 9076861016248450646038) (lf 11208417415)) (node (lf 11745468587) (lf 8265006115321614434320) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453701) (lf 123159664394326) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443580645) (lf 630578719991365640) (lf 16443580645) (lf 16443580645))) (node (node (lf 7527046286980976582788) (lf 3244397) (lf 1153056755543883812) (lf 7527046286980976582788)) (node (lf 12282405043) (lf 8855446045267516456984) (lf 12282405043) (lf 12282405043)) (node (lf 130305886871693) (lf 828747553117241358) (lf 130305886871693) (lf 130305886871693)) (node (lf 8855504637150434525356) (lf 972852292208951304) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 810733705035423876) (lf 783715955829489692) (lf 972885277557784644) (lf 810733705035423876)) (node (lf 9076653869361651925142) (lf 98967589650476) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748167) (lf 1107975678689460260) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800663) (lf 8707836057283482812428) (lf 8523800663) (lf 8523800663))) (node (node (lf 778255) (lf 1335380) (lf 1153052362060709992) (lf 778255)) (node (lf 4362592303) (lf 139650057355316) (lf 4362592303) (lf 4362592303)) (node (lf 9224371956932425629850) (lf 1130531063107223622) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3260675) (lf 7969732111551181389844) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 9002839851673342902292) (lf 155653)) (node (lf 532509) (lf 14362632278) (lf 1153052362329145452) (lf 532509)) (node (lf 8523341879) (lf 105565330604086) (lf 8523341879) (lf 8523341879)) (node (lf 6241820749) (lf 1130538759688732742) (lf 6241820749) (lf 6241820749))) (node (node (lf 1140924423) (lf 3473723) (lf 7231871364596804927524) (lf 1140924423)) (node (lf 8633859947400709554314) (lf 7896107262643771342864) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874311) (lf 9372026976508780085344) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676901) (lf 1152998479547695112) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961448974183116652550) (lf 3375473) (lf 7305793449980110340134) (lf 9961448974183116652550)) (node (lf 8929043885775664726162) (lf 6715389547731715719196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1062970472097464516) (lf 137998239399950) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69826572574827) (lf 140746615816200) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 100615582834835) (lf 963856087935901724) (lf 140750642348100) (lf 100615582834835)) (node (lf 3825655861) (lf 105564659515436) (lf 3825655861) (lf 3825655861)) (node (lf 122610110881943) (lf 1130504672680280102) (lf 122610110881943) (lf 122610110881943)) (node (lf 140204310421719) (lf 9076861010750892507148) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1335443) (lf 3178773) (lf 9003074038853966594068) (lf 1335443)) (node (lf 319523) (lf 6715299469142098378768) (lf 319523) (lf 319523)) (node (lf 12953559225) (lf 8855337980866691924032) (lf 12953559225) (lf 12953559225)) (node (lf 17114587351) (lf 1044953871208480856) (lf 17114587351) (lf 17114587351))) (node (node (lf 900803497552822404) (lf 3211591) (lf 9076626836764408348708) (lf 900803497552822404)) (node (lf 15906218125) (lf 131951059927056) (lf 15906218125) (lf 15906218125)) (node (lf 99135754527527676485861384) (lf 137997836746760) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257863) (lf 1153002877594271752) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361882121) (lf 3416479) (lf 1153051258119880742) (lf 44531361882121)) (node (lf 99517816152213) (lf 8264952078723155656732) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395977) (lf 137998642053140) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974385) (lf 6789041407241773760524) (lf 1974385) (lf 1974385))) (node (node (lf 48929945346069) (lf 11543273516) (lf 1044943972181082182) (lf 48929945346069)) (node (lf 106115288703129) (lf 7527082325669036064814) (lf 106115288703129) (lf 106115288703129)) (node (lf 48934106603545) (lf 1130538757541249062) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986815033) (lf 1153011674090078222) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 11074084997) (lf 3195173) (lf 7969741119849947774998) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 8264843985735028801552) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 8265060189303468556360) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 1071984265065775208) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 24740957921293) (lf 3244369) (lf 9002902910864219226148) (lf 24740957921293)) (node (lf 16040452263) (lf 7084360455804573614104) (lf 16040452263) (lf 16040452263)) (node (lf 1044953874296242312) (lf 1130484879725854732) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1080992019110461640) (lf 747672310303211528) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 14161207443) (lf 918841536031588368) (lf 972878680488017976) (lf 14161207443)) (node (lf 65424767508519) (lf 9371810766343270563868) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728595) (lf 891797948437413910) (lf 1728595) (lf 1728595)) (node (lf 16175177961) (lf 8560027917512914272268) (lf 16175177961) (lf 16175177961))) (node (node (lf 119307280507029) (lf 105558753960000) (lf 1062968266563715152) (lf 119307280507029)) (node (lf 2056381) (lf 123156980039726) (lf 2056381) (lf 2056381)) (node (lf 123709622395033) (lf 1130534360702631992) (lf 123709622395033) (lf 123709622395033)) (node (lf 14093884496544902529086) (lf 9002893891570336563214) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 4764852231) (lf 3408175) (lf 1062931982679932950) (lf 4764852231)) (node (lf 7046897703) (lf 8264952072126085890064) (lf 7046897703) (lf 7046897703)) (node (lf 98531217821732469624815622) (lf 13690896460) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 1108019659154571380) (lf 1876069) (lf 1876069))) (node (node (lf 95118293082253) (lf 3490139) (lf 8707908128071660404772) (lf 95118293082253)) (node (lf 16174817425) (lf 8855337958876459368472) (lf 16174817425) (lf 16174817425)) (node (lf 44535388872717) (lf 1130533258238197772) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722662957) (lf 8560172030501967134728) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 99516071190675) (lf 878307490654584856) (lf 9003074058645175894072) (lf 99516071190675)) (node (lf 101717107859607) (lf 8855401011470265925660) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106587207) (lf 1130512369127571492) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852433461) (lf 882782498147827724) (lf 7852433461) (lf 7852433461))) (node (node (lf 1286173) (lf 1008918477656555596) (lf 9003056061838852423768) (lf 1286173)) (node (lf 4094074909) (lf 109963242962996) (lf 4094074909) (lf 4094074909)) (node (lf 2056413) (lf 1098986069473263684) (lf 2056413) (lf 2056413)) (node (lf 141303419248833) (lf 6051207677487115059220) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 1106053) (lf 3211529) (lf 8560172037099036901396) (lf 1106053)) (node (lf 794649) (lf 15033720928) (lf 1153056760912593012) (lf 794649)) (node (lf 12953575607) (lf 918834385179476022) (lf 12953575607) (lf 12953575607)) (node (lf 15101304989) (lf 138003205521488) (lf 15101304989) (lf 15101304989))) (node (node (lf 4899151881) (lf 3408193) (lf 8560036937906308562980) (lf 4899151881)) (node (lf 11068532865973856059428) (lf 7896125277042280857616) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729259986953) (lf 1130480481410842632) (lf 57729259986953) (lf 57729259986953)) (node (lf 9003074085041038983332) (lf 8559928836122088685576) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11745239183) (lf 3482023) (lf 7969885243834116915238) (lf 11745239183)) (node (lf 31339638464533) (lf 94568469331996) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854107422429315212) (lf 1062934733740933134) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503521126143666995246) (lf 8707908112678497615880) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118209782161559) (lf 1080953531236483100) (lf 9076770969544670511172) (lf 118209782161559)) (node (lf 4362543157) (lf 109962706092076) (lf 4362543157) (lf 4362543157)) (node (lf 135804116164807) (lf 91269867634726) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310323383) (lf 1153003977508569102) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 872488965) (lf 3277079) (lf 6789140491931134230550) (lf 872488965)) (node (lf 1368227) (lf 684626313834856464) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151800) (lf 8265060184905422045248) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 12986944728738600517712) (lf 1062968267570511960) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1006739467) (lf 3342663) (lf 7969876235535350530084) (lf 1006739467)) (node (lf 1433647) (lf 7379400274593406222360) (lf 1433647) (lf 1433647)) (node (lf 128107668906183) (lf 1130531058946473992) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911015) (lf 8781325793804024987656) (lf 16040911015) (lf 16040911015))) (node (node (lf 79724190736521) (lf 3441023) (lf 882806687403638840) (lf 79724190736521)) (node (lf 101716973625493) (lf 819740899725983772) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750395921) (lf 1044920335634071572) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129722695761) (lf 6051198665889813790732) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 31337759301641) (lf 1008901984982138926) (lf 140750776565830) (lf 31337759301641)) (node (lf 105565532897432) (lf 8264961095818015064110) (lf 105565532897432) (lf 105565532897432)) (node (lf 53332287332425) (lf 1130511270958104632) (lf 53332287332425) (lf 53332287332425)) (node (lf 7852466233) (lf 8707610878401625505806) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 13221601413) (lf 3227943) (lf 9002839852772854530070) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 6420241635954756255760) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907571875973) (lf 1008916274136907848) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876163) (lf 1108013062084804712) (lf 1876163) (lf 1876163))) (node (node (lf 42334217805837) (lf 3424597) (lf 1044925280483409956) (lf 42334217805837)) (node (lf 96218744414351) (lf 8264961083723387158552) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679563) (lf 1130494775330652172) (lf 1679563) (lf 1679563)) (node (lf 131957033582792) (lf 9002758780282980319240) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 46731190509587) (lf 1008895936393117712) (lf 1107986671322398776) (lf 46731190509587)) (node (lf 65424633159703) (lf 109961632350236) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309182611) (lf 1062934734277804054) (lf 16309182611) (lf 16309182611)) (node (lf 1990771) (lf 1153011673955860492) (lf 1990771) (lf 1990771))) (node (node (lf 101715094446217) (lf 12885426211) (lf 1062977062656868432) (lf 101715094446217)) (node (lf 2056383) (lf 7084369478396991160372) (lf 2056383) (lf 2056383)) (node (lf 1008925627905540248) (lf 1130512371275055172) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 141304358953199) (lf 9002902898769591320590) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 9597689991) (lf 3424565) (lf 8781623039076013375510) (lf 9597689991)) (node (lf 7046733833) (lf 7896026197850478526480) (lf 7046733833) (lf 7046733833)) (node (lf 13490512007) (lf 131955086458956) (lf 13490512007) (lf 13490512007)) (node (lf 7047258149) (lf 140754334695542) (lf 7047258149) (lf 7047258149))) (node (node (lf 112710479093893) (lf 3440993) (lf 1153049058962374692) (lf 112710479093893)) (node (lf 1080969475363537040) (lf 8855355973274968883224) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 100344237589254090412032012) (lf 140747891376140) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057873101) (lf 1153029265873731592) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 99516071190661) (lf 1008895936929988632) (lf 1153055657374416952) (lf 99516071190661)) (node (lf 135801968418983) (lf 123155772080156) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426915254295) (lf 972867689868099620) (lf 65426915254295) (lf 65426915254295)) (node (lf 134706416615604) (lf 8560181039900245147660) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 121506572181645) (lf 13690830915) (lf 9076861052532334362712) (lf 121506572181645)) (node (lf 12953559197) (lf 12080283700) (lf 12953559197) (lf 12953559197)) (node (lf 2056415) (lf 140750642962500) (lf 2056415) (lf 2056415)) (node (lf 1157564758318907584) (lf 9002686729286012026900) (lf 1157564758318907584) (lf 1157564758318907584))))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 9002902902068126203924) (lf 1597573)) (node (lf 1946361873) (lf 16107462768) (lf 1946361873) (lf 1946361873)) (node (lf 17114325175) (lf 117659958689846) (lf 17114325175) (lf 17114325175)) (node (lf 794719) (lf 138004547862608) (lf 794719) (lf 794719))) (node (node (lf 110511187370119) (lf 3547567) (lf 1153012775078117412) (lf 110511187370119)) (node (lf 11611234469) (lf 1080943082922999824) (lf 11611234469) (lf 11611234469)) (node (lf 57730333745221) (lf 698140414741495816) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986864231) (lf 6124985639985762959368) (lf 7986864231) (lf 7986864231))) (node (node (lf 1187857) (lf 3375481) (lf 1098969576328790054) (lf 1187857)) (node (lf 93089501971846011145191444) (lf 7527055294175667142684) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14966907023) (lf 1098963530759962638) (lf 14966907023) (lf 14966907023)) (node (lf 140203907735727) (lf 1153049057083326472) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 963853893275631750) (lf 13087506460) (lf 9003056050843736145988) (lf 963853893275631750)) (node (lf 3825639449) (lf 1008900880974118956) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571222) (lf 1044926383417786406) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144050111280365750) (lf 7305649321597894688782) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1409392645) (lf 3522845) (lf 7969732112650693017622) (lf 1409392645)) (node (lf 3557138469) (lf 6420169578360718196752) (lf 3557138469) (lf 3557138469)) (node (lf 680003) (lf 1080969471202066496) (lf 680003) (lf 680003)) (node (lf 123709958095064) (lf 1098997066737025112) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 13624254603) (lf 3539273) (lf 9002893903664964468772) (lf 13624254603)) (node (lf 11142328842320922066958) (lf 8855139800492854706200) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 119310502109321) (lf 1098963530357309448) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 6789140484234552836104) (lf 1908841) (lf 1908841))) (node (node (lf 79724123619464) (lf 878285499884830736) (lf 9002893914660080746552) (lf 79724123619464)) (node (lf 6936804533563976614036) (lf 100066027552796) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62127843385361) (lf 1130537656821645332) (lf 62127843385361) (lf 62127843385361)) (node (lf 1657386792527921232) (lf 6051207673089068548108) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 5972893717) (lf 12080930868) (lf 1153040265150922822) (lf 5972893717)) (node (lf 516147) (lf 8265042160611307880494) (lf 516147) (lf 516147)) (node (lf 5973385241) (lf 138001057972280) (lf 5973385241) (lf 5973385241)) (node (lf 1693418338862694456) (lf 8707691943194918322190) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 7231862348606289805445) (lf 3424553) (lf 8707745990788493377558) (lf 7231862348606289805445)) (node (lf 1035927981531652258) (lf 7379481334988652527632) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1026930679425286276) (lf 8265105225299742343240) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892547) (lf 1071986464089030764) (lf 1892547) (lf 1892547))) (node (node (lf 81000834017453136398098436) (lf 3408215) (lf 1107975676206120996) (lf 81000834017453136398098436)) (node (lf 11745468561) (lf 864774696976515096) (lf 11745468561) (lf 11745468561)) (node (lf 1663115) (lf 1130512367516958732) (lf 1663115) (lf 1663115)) (node (lf 16040960235) (lf 7969822176946659196936) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190509573) (lf 9664225296) (lf 8781623057767711047736) (lf 46731190509573)) (node (lf 93696104703966975552176150) (lf 112160655638556) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327403610133) (lf 140747891458070) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662515) (lf 8707610877302113878028) (lf 16443662515) (lf 16443662515))) (node (node (lf 828746454143238280) (lf 1144021520621748288) (lf 140753058463824) (lf 828746454143238280)) (node (lf 2056363) (lf 8855256909476329340980) (lf 2056363) (lf 2056363)) (node (lf 761931) (lf 972885279906660420) (lf 761931) (lf 761931)) (node (lf 9445881521099734106334) (lf 8560262105793049591822) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 10134610055) (lf 3408183) (lf 9003056025554968707094) (lf 10134610055)) (node (lf 10920940896786177097736) (lf 9371765723749927010320) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 15503777927) (lf 15033172052) (lf 15503777927) (lf 15503777927)) (node (lf 7852564549) (lf 6124949611188743929864) (lf 7852564549) (lf 7852564549))) (node (node (lf 7527046280383705464964) (lf 3162467) (lf 1153051257985663012) (lf 7527046280383705464964)) (node (lf 3691421747) (lf 10201235480) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114897932) (lf 738675560569667598) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057823917) (lf 8707754990291166740488) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 810733705035423890) (lf 10201096216) (lf 8707755023276515573828) (lf 810733705035423890)) (node (lf 135801968320663) (lf 7527055302971760164908) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 1130533259848810532) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800691) (lf 1098955282677628940) (lf 8523800691) (lf 8523800691))) (node (node (lf 990895282651873420) (lf 117653516222499) (lf 1153056759033544792) (lf 990895282651873420)) (node (lf 864795044384964764) (lf 123157382692916) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1728667) (lf 972886381565771846) (lf 1728667) (lf 1728667)) (node (lf 3195139) (lf 7231862348601457147924) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597575) (lf 3162383) (lf 140747421122580) (lf 1597575)) (node (lf 4362280977) (lf 17046683715) (lf 4362280977) (lf 4362280977)) (node (lf 1441187619047702584) (lf 131953610063926) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321431) (lf 135248185573456) (lf 15101321431) (lf 15101321431))) (node (node (lf 110511187435657) (lf 3260741) (lf 7969822192339821985828) (lf 110511187435657)) (node (lf 11611185293) (lf 8855401004873196158992) (lf 11611185293) (lf 11611185293)) (node (lf 48933703852041) (lf 882790748243132424) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798631) (lf 666607517010395144) (lf 7986798631) (lf 7986798631))) (node (node (lf 1140973577) (lf 3506553) (lf 8707908129171172032550) (lf 1140973577)) (node (lf 93091568025198314593222676) (lf 7084360458003596869660) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 130855441318030) (lf 738675560972320788) (lf 130855441318030) (lf 130855441318030)) (node (lf 17114718439) (lf 1153052355618258952) (lf 17114718439) (lf 17114718439))) (node (node (lf 963870385950048390) (lf 918828892922937388) (lf 9076861041537218084932) (lf 963870385950048390)) (node (lf 466969) (lf 123156845821996) (lf 466969) (lf 466969)) (node (lf 1777753) (lf 1071947981182058534) (lf 1777753) (lf 1777753)) (node (lf 7986913385) (lf 8707601871202370748430) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 4630683653) (lf 3490079) (lf 9002749780780306956310) (lf 4630683653)) (node (lf 810742502000967812) (lf 7379400270195359711248) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1728707) (lf 123158187999296) (lf 1728707) (lf 1728707)) (node (lf 140752589652184) (lf 1130538760896692312) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 7453250302387237781643) (lf 3457357) (lf 7969885242734605287460) (lf 7453250302387237781643)) (node (lf 11745452175) (lf 6715398552731947221016) (lf 11745452175) (lf 11745452175)) (node (lf 972888033719779464) (lf 140747891343368) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584161865) (lf 8707601867903835865096) (lf 7584161865) (lf 7584161865))) (node (node (lf 10134659219) (lf 878300893047848976) (lf 8560181064089500958776) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 864776895999770652) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12396716465226405969936) (lf 738672810515529750) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419363561) (lf 7231862344203410636812) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5973155865) (lf 900825489529700416) (lf 1153049061244076102) (lf 5973155865)) (node (lf 1564861) (lf 112161863598126) (lf 1564861) (lf 1564861)) (node (lf 103971162662587912732344344) (lf 1130531062167699512) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2089211) (lf 882783597659455502) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2617319431) (lf 3440941) (lf 8560181045397803286550) (lf 2617319431)) (node (lf 3825524773) (lf 95667175669776) (lf 3825524773) (lf 3825524773)) (node (lf 47833655336967) (lf 131954818023496) (lf 47833655336967) (lf 47833655336967)) (node (lf 1925283) (lf 1130538762238869612) (lf 1925283) (lf 1925283))) (node (node (lf 112710479093899) (lf 3277145) (lf 8781623046772594769956) (lf 112710479093899)) (node (lf 16174669969) (lf 7527172385566955733016) (lf 16174669969) (lf 16174669969)) (node (lf 59928820162635) (lf 972854493581082636) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943787) (lf 1153022668803866632) (lf 16040943787) (lf 16040943787))) (node (node (lf 83418980840616371656237074) (lf 702645109250031640) (lf 8781695115361749106744) (lf 83418980840616371656237074)) (node (lf 135802102669491) (lf 1080949679992766492) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400632852) (lf 828752501791981604) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9224480056519836713138) (lf 828739302619283468) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 972878684850651272) (lf 963880277192015939) (lf 140753461166160) (lf 972878684850651272)) (node (lf 4362575925) (lf 105565196386356) (lf 4362575925) (lf 4362575925)) (node (lf 12765696389844770111562) (lf 1062957274601717828) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 9408965512754617893054) (lf 1153049057485979662) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355901063) (lf 3522871) (lf 1153051257046138902) (lf 13355901063)) (node (lf 11611234443) (lf 105562780467216) (lf 11611234443) (lf 11611234443)) (node (lf 48933166964805) (lf 9371954913417183887446) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241477) (lf 7969624018563054534664) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 3309933) (lf 828753596270444582) (lf 1171471)) (node (lf 12148170899) (lf 123155503644696) (lf 12148170899) (lf 12148170899)) (node (lf 130306960629957) (lf 1130504671069667342) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080994218401956012) (lf 1044909887320621064) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1237015) (lf 864780749122306076) (lf 1044942872669454404) (lf 1237015)) (node (lf 9076626847213796245654) (lf 7084369473998944649260) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415315) (lf 140748495478820) (lf 135804250415315) (lf 135804250415315)) (node (lf 8523800631) (lf 8707908114877520871436) (lf 8523800631) (lf 8523800631))) (node (node (lf 4228046863) (lf 688195) (lf 9076897090125446414440) (lf 4228046863)) (node (lf 532543) (lf 7527136373262611120182) (lf 532543) (lf 532543)) (node (lf 1810525) (lf 1062958374113345606) (lf 1810525) (lf 1810525)) (node (lf 3293443) (lf 8560027921910960783380) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 155659) (lf 3514795) (lf 1153022669609173012) (lf 155659)) (node (lf 794653) (lf 14362001475) (lf 9076897092324469669996) (lf 794653)) (node (lf 516143) (lf 9371810780636921724982) (lf 516143) (lf 516143)) (node (lf 6241820701) (lf 140750777180230) (lf 6241820701) (lf 6241820701))) (node (node (lf 1140924421) (lf 3522875) (lf 7305658340891777351716) (lf 1140924421)) (node (lf 1417261) (lf 8265042144118633463824) (lf 1417261) (lf 1417261)) (node (lf 44535120453641) (lf 139653010145376) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547845) (lf 6051171642093026263048) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731956875) (lf 3408241) (lf 882796791798988838) (lf 9731956875)) (node (lf 1482805) (lf 774704903452196892) (lf 1482805) (lf 1482805)) (node (lf 990904631520952460) (lf 972862741193359374) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826572574767) (lf 8560262102494514708488) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118207768879251) (lf 963856087936163868) (lf 8560262135479863541828) (lf 118207768879251)) (node (lf 3825655861) (lf 7527172396562072010796) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415303) (lf 882796796832153638) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310421687) (lf 1153051256375050252) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1597587) (lf 3195157) (lf 9076861015148939018260) (lf 1597587)) (node (lf 352291) (lf 7084234350616960499728) (lf 352291) (lf 352291)) (node (lf 141300197728441) (lf 109964048269376) (lf 141300197728441) (lf 141300197728441)) (node (lf 2089183) (lf 1044953869060997208) (lf 2089183) (lf 2089183))) (node (node (lf 900803498022609030) (lf 3227975) (lf 1153022670682914852) (lf 900803498022609030)) (node (lf 103915460010125) (lf 9372026932528314974224) (lf 103915460010125) (lf 103915460010125)) (node (lf 119310502125765) (lf 972862740790706184) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257831) (lf 6789077433839769534472) (lf 15638257831) (lf 15638257831))) (node (node (lf 5435957261) (lf 3359103) (lf 9076897053841562697766) (lf 5435957261)) (node (lf 103916265447589) (lf 98966515908636) (lf 103916265447589) (lf 103916265447589)) (node (lf 62127843418185) (lf 972862741596012564) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946281) (lf 639588118269378572) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1677910025) (lf 13087637548) (lf 1062958370958999622) (lf 1677910025)) (node (lf 864792845495992472) (lf 8264952088618760306734) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510288983) (lf 140748629696550) (lf 6510288983) (lf 6510288983)) (node (lf 7986683961) (lf 6789149494732342476814) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 13221568645) (lf 3227941) (lf 1153012774138593302) (lf 13221568645)) (node (lf 1368103) (lf 8855139796094808195088) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 8855355999663247949896) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 1130534363923857512) (lf 1892581) (lf 1892581))) (node (node (lf 42333143965709) (lf 3342673) (lf 9076689887159191650340) (lf 42333143965709)) (node (lf 12819226767) (lf 7896017195049270280216) (lf 12819226767) (lf 12819226767)) (node (lf 1663051) (lf 698140415009931276) (lf 1663051) (lf 1663051)) (node (lf 131957033582820) (lf 7969741112153366380552) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 7748434236364146507923) (lf 79170474893328) (lf 1044936275599687736) (lf 7748434236364146507923)) (node (lf 65424767508503) (lf 7527172387765978988572) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839167571) (lf 972862741730230294) (lf 5839167571) (lf 5839167571)) (node (lf 17248952557) (lf 8707601870102859120652) (lf 17248952557) (lf 17248952557))) (node (node (lf 101715094462601) (lf 1008911880586788928) (lf 1098997064119550032) (lf 101715094462601)) (node (lf 1564851) (lf 9371954891426951331886) (lf 1564851) (lf 1564851)) (node (lf 123159866687688) (lf 1130537659237564472) (lf 123159866687688) (lf 123159866687688)) (node (lf 14093884496544902398014) (lf 891790796914212878) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2617434119) (lf 3457327) (lf 1098960780235767830) (lf 2617434119)) (node (lf 7046750217) (lf 98965710602256) (lf 7046750217) (lf 7046750217)) (node (lf 12027736550504384708614) (lf 117661435084876) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315726437) (lf 1130538762775740532) (lf 7315726437) (lf 7315726437))) (node (node (lf 112710479126669) (lf 3318163) (lf 8781695104366632828964) (lf 112710479126669)) (node (lf 105564794618000) (lf 109961363914776) (lf 105564794618000) (lf 105564794618000)) (node (lf 59928820162573) (lf 1130534357749841932) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722466349) (lf 8707745983091911983112) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 99516339626131) (lf 918823944382414872) (lf 9076861034940148318264) (lf 99516339626131)) (node (lf 135802102669479) (lf 117658213859356) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232775721031) (lf 90170356006948) (lf 52232775721031) (lf 52232775721031)) (node (lf 16443654372) (lf 7969876222341210996748) (lf 16443654372) (lf 16443654372))) (node (node (lf 1946329101) (lf 1080976071694614604) (lf 9076843038133824847960) (lf 1946329101)) (node (lf 4094009373) (lf 918833285667848244) (lf 4094009373) (lf 4094009373)) (node (lf 1810587) (lf 1130537660042870852) (lf 1810587) (lf 1810587)) (node (lf 141304291786976) (lf 6789077440436839301140) (lf 141304291786976) (lf 141304291786976))))) (node (node (node (node (lf 1138821) (lf 3227913) (lf 9002893894868871446548) (lf 1138821)) (node (lf 532497) (lf 15033172035) (lf 532497) (lf 532497)) (node (lf 12953575599) (lf 8265060179407863906358) (lf 12953575599) (lf 12953575599)) (node (lf 14832738461) (lf 127553751547984) (lf 14832738461) (lf 14832738461))) (node (node (lf 79791760533807327459983364) (lf 3440961) (lf 8707610890496253411364) (lf 79791760533807327459983364)) (node (lf 11068532857727317475340) (lf 8265060158517142978576) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933703852101) (lf 698136016694919176) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 8707502788712033533960) (lf 1892455) (lf 1892455))) (node (node (lf 11745222795) (lf 3506545) (lf 8560181054193896308774) (lf 11745222795)) (node (lf 64325255864357) (lf 9371720694350722990108) (lf 64325255864357) (lf 64325255864357)) (node (lf 1062970472097415308) (lf 1130533258372415502) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194347) (lf 8781695088973470040072) (lf 16175194347) (lf 16175194347))) (node (node (lf 118209782145171) (lf 1080971123422527516) (lf 1153040265016705092) (lf 118209782145171)) (node (lf 4362543157) (lf 8265060173910305767468) (lf 4362543157) (lf 4362543157)) (node (lf 135804116066455) (lf 137999850012710) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310192311) (lf 6125057700878335901710) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1409359877) (lf 3375389) (lf 7231862349700968775702) (lf 1409359877)) (node (lf 1400995) (lf 7895891089861657165840) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 112163071557696) (lf 565315) (lf 565315)) (node (lf 141302345490649) (lf 1130533263338471512) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 2885804043) (lf 3408201) (lf 8560172045895129923620) (lf 2885804043)) (node (lf 61026049777679) (lf 702645110390882328) (lf 61026049777679) (lf 61026049777679)) (node (lf 119310502125705) (lf 1062934733338279944) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781959) (lf 9002686722688942260232) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731956877) (lf 3473791) (lf 7969876246530466807864) (lf 9731956877)) (node (lf 134702591025317) (lf 7896026204447548293148) (lf 134702591025317) (lf 134702591025317)) (node (lf 62127843418129) (lf 1130531059751780372) (lf 62127843418129) (lf 62127843418129)) (node (lf 1657386792662171752) (lf 6789068428839538032652) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 48929945346057) (lf 1144009973803499566) (lf 8560262136579375169606) (lf 48929945346057)) (node (lf 105565532881048) (lf 100067235512366) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510288981) (lf 891813891691561016) (lf 6510288981) (lf 6510288981)) (node (lf 7047159865) (lf 9002758783581515202574) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 11074183301) (lf 3309863) (lf 9076626829067826954262) (lf 11074183301)) (node (lf 100617059360903) (lf 8264916043329066860560) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026932878649893058) (lf 1080973869248577608) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876131) (lf 1130538761970434152) (lf 1876131) (lf 1876131))) (node (node (lf 80999653353768227677749252) (lf 3473749) (lf 1062939679261327396) (lf 80999653353768227677749252)) (node (lf 131403384938639) (lf 8855256894083166552088) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772262603) (lf 828747552983023628) (lf 15772262603) (lf 15772262603)) (node (lf 131957033566408) (lf 1153012773199069192) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 29139004497941) (lf 1008913528579162128) (lf 140749837041720) (lf 29139004497941)) (node (lf 93694038668630720082395158) (lf 918820091528314908) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1089988771729391762) (lf 1071941933532561430) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986913395) (lf 7231871351402665394188) (lf 7986913395) (lf 7986913395))) (node (node (lf 119307280490633) (lf 12886237248) (lf 1071984262045827152) (lf 119307280490633)) (node (lf 1466539) (lf 7527091336166825705524) (lf 1466539) (lf 1466539)) (node (lf 123159866572952) (lf 107762542051396) (lf 123159866572952) (lf 123159866572952)) (node (lf 141304358887647) (lf 972855590743834638) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 10134560903) (lf 3473717) (lf 9076770944255903072278) (lf 10134560903)) (node (lf 7046897673) (lf 8264961079325340647440) (lf 7046897673) (lf 7046897673)) (node (lf 127008023060679) (lf 139651667968076) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852630117) (lf 5239505895649074839560) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552966797) (lf 3473761) (lf 8781713118765142343716) (lf 112711552966797)) (node (lf 131954281660560) (lf 112160387203096) (lf 131954281660560) (lf 131954281660560)) (node (lf 100344827885064449117683724) (lf 140754333827084) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057873069) (lf 891787498379329544) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516339626117) (lf 1008913529116033048) (lf 891820483728162884) (lf 99516339626117)) (node (lf 135801968418967) (lf 131951865233436) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426780905495) (lf 1044925283906158628) (lf 65426780905495) (lf 65426780905495)) (node (lf 134706416615604) (lf 972854491232206860) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 846763051944411276) (lf 13691805772) (lf 1153051261475323992) (lf 846763051944411276)) (node (lf 12685058221) (lf 1144013269855010868) (lf 12685058221) (lf 12685058221)) (node (lf 1826971) (lf 140754334285892) (lf 1826971) (lf 1826971)) (node (lf 141303352131776) (lf 1153003977911222292) (lf 141303352131776) (lf 141303352131776))))) (node (node (node (node (lf 1138823) (lf 3244301) (lf 972858889278717972) (lf 1138823)) (node (lf 4362313753) (lf 16107044931) (lf 4362313753) (lf 4362313753)) (node (lf 17114325167) (lf 8855446061760190873654) (lf 17114325167) (lf 17114325167)) (node (lf 8523604055) (lf 138004682096720) (lf 8523604055) (lf 8523604055))) (node (node (lf 84122371432581) (lf 3178821) (lf 7231952429390097743908) (lf 84122371432581)) (node (lf 11611234445) (lf 9664364560) (lf 11611234445) (lf 11611234445)) (node (lf 48933166948361) (lf 738675560167014408) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927751) (lf 6789068426640514777096) (lf 7449927751) (lf 7449927751))) (node (node (lf 9346855575561) (lf 3408249) (lf 140748629082150) (lf 9346855575561)) (node (lf 93091568025198314593337380) (lf 783712102706954268) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16040648847) (lf 140747891392526) (lf 16040648847) (lf 16040648847)) (node (lf 16175194287) (lf 9003074032256896827400) (lf 16175194287) (lf 16175194287))) (node (node (lf 963870386017198226) (lf 1144003926019784732) (lf 9076843027138708570180) (lf 963870386017198226)) (node (lf 4362543129) (lf 11543412780) (lf 4362543129) (lf 4362543129)) (node (lf 9076770979996205891734) (lf 1130531060959739942) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144050111280234678) (lf 738668409583337486) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 2483134469) (lf 3359007) (lf 8560027923010472411158) (lf 2483134469)) (node (lf 88255274414894044026257412) (lf 6641530507245635469328) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 12885590080) (lf 1614019) (lf 1614019)) (node (lf 1153045214564942040) (lf 1098997064589541464) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 11476787339) (lf 3375437) (lf 9076680879959936892964) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 85772107743256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128106595131529) (lf 1130537656016338952) (lf 128106595131529) (lf 128106595131529)) (node (lf 860261) (lf 738665111048454152) (lf 860261) (lf 860261))) (node (node (lf 1204243) (lf 878287698908119056) (lf 1153029269094957112) (lf 1204243)) (node (lf 9002857885867424759972) (lf 9371765730346996776988) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62128917192721) (lf 1107970730417373204) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192107241) (lf 1153003977374351372) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 48929945329673) (lf 12080144436) (lf 8707908146763358076998) (lf 48929945329673)) (node (lf 516139) (lf 109962840309806) (lf 516139) (lf 516139)) (node (lf 6510288969) (lf 972878684984377400) (lf 6510288969) (lf 6510288969)) (node (lf 1693418338057388088) (lf 9002839848374808018958) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 1105927) (lf 3457321) (lf 9002893895968383074326) (lf 1105927)) (node (lf 1035923583015338118) (lf 7527055287578597376016) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026932878448541828) (lf 117661166649416) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892515) (lf 1099008061853302892) (lf 1892515) (lf 1892515))) (node (node (lf 86321394720907) (lf 3424599) (lf 140748494864420) (lf 86321394720907)) (node (lf 16174669997) (lf 7896071238244798824472) (lf 16174669997) (lf 16174669997)) (node (lf 15772246155) (lf 85221547048972) (lf 15772246155) (lf 15772246155)) (node (lf 15906726091) (lf 8560117987306438590472) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801187861) (lf 13087408144) (lf 9002983986652628320312) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 9371864809538799108124) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135043605) (lf 140754333909014) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 9076545758776975998988) (lf 16577880275) (lf 16577880275))) (node (node (lf 972861642219094152) (lf 918844286085726280) (lf 1099008059235991632) (lf 972861642219094152)) (node (lf 2056347) (lf 100067638165556) (lf 2056347) (lf 2056347)) (node (lf 778323) (lf 1130522266879852612) (lf 778323) (lf 778323)) (node (lf 9445881521099734106302) (lf 8707908115977032499214) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 11208351879) (lf 3424567) (lf 1153049058022850582) (lf 11208351879)) (node (lf 1333122668064702472) (lf 7379562399781945344016) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 8486466154191170060422) (lf 16107044948) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6778560549) (lf 6789032397843495747592) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046286980976582794) (lf 3195235) (lf 1153052357497307172) (lf 7527046286980976582794)) (node (lf 3557187603) (lf 8265105198911463276568) (lf 3557187603) (lf 3557187603)) (node (lf 130305886871749) (lf 747682759824424974) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080994218402152652) (lf 9076689871766028861448) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 810731505810817156) (lf 13087473688) (lf 9002902928456405270596) (lf 810731505810817156)) (node (lf 7010591510958326464662) (lf 95669054717996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511405016791359471638) (lf 1071946881670430756) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986896983) (lf 140746884251660) (lf 7986896983) (lf 7986896983))) (node (node (lf 8117414155484147122316) (lf 123156241842260) (lf 9076861061328427384936) (lf 8117414155484147122316)) (node (lf 1564735) (lf 9371954894725486215220) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 1130522267014070342) (lf 2056395) (lf 2056395)) (node (lf 3219847) (lf 7305649324896429572116) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204363) (lf 3244303) (lf 8707908119275567382548) (lf 1204363)) (node (lf 6510092313) (lf 5756068777307456864272) (lf 6510092313) (lf 6510092313)) (node (lf 12953575609) (lf 139650191573046) (lf 12953575609) (lf 12953575609)) (node (lf 1843423) (lf 138005219033168) (lf 1843423) (lf 1843423))) (node (node (lf 684626317392527492) (lf 3293509) (lf 8560118002699601379364) (lf 684626317392527492)) (node (lf 15906218149) (lf 117657408552976) (lf 15906218149) (lf 15906218149)) (node (lf 57729796874249) (lf 1130511267736879112) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 7969660047360073564168) (lf 6912794663) (lf 6912794663))) (node (node (lf 44531361898505) (lf 3539321) (lf 9003056034351061729318) (lf 44531361898505)) (node (lf 101716973740197) (lf 7379508363183486566428) (lf 101716973740197) (lf 101716973740197)) (node (lf 130856783528078) (lf 747682760227078164) (lf 130856783528078) (lf 130856783528078)) (node (lf 16040911023) (lf 1153055654153191432) (lf 16040911023) (lf 16040911023))) (node (node (lf 1253401) (lf 918841537910636588) (lf 1153051260133146692) (lf 1253401)) (node (lf 106115288719541) (lf 9371954890327439704108) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287348821) (lf 1130534359494672422) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986913369) (lf 8781388847497343172622) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 4630814725) (lf 3244321) (lf 9076536757075279380502) (lf 4630814725)) (node (lf 1026919682631049378) (lf 7526974222785304559632) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1613893) (lf 131954281152576) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 140754334449752) (lf 843877) (lf 843877))) (node (node (lf 1155085) (lf 3490125) (lf 8560181053094384680996) (lf 1155085)) (node (lf 16040452267) (lf 783709903683698712) (lf 16040452267) (lf 16040452267)) (node (lf 1044945627757707400) (lf 140754333794312) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 860233) (lf 9002749773083725561864) (lf 860233) (lf 860233))) (node (node (lf 12013707411) (lf 864780748316999696) (lf 8707755016679445807160) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 8265006121918684200988) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12396716473473078755344) (lf 747682760361295894) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16175194345) (lf 7305649320498383061004) (lf 16175194345) (lf 16175194345))) (node (node (lf 48932092846089) (lf 918839888039215168) (lf 9076861042636729712710) (lf 48932092846089)) (node (lf 1548467) (lf 11677630510) (lf 1548467) (lf 1548467)) (node (lf 123709622509769) (lf 1062950677531951160) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056435) (lf 7969876223440722624526) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4764803079) (lf 3457325) (lf 9002902903167637831702) (lf 4764803079)) (node (lf 2617548809) (lf 6715425569931664982032) (lf 2617548809) (lf 2617548809)) (node (lf 12027736550504451858498) (lf 139651399532616) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1990851) (lf 140754334613612) (lf 1990851) (lf 1990851))) (node (node (lf 86321394720901) (lf 3359067) (lf 9002983975657512042532) (lf 86321394720901)) (node (lf 12953428113) (lf 900803493995544600) (lf 12953428113) (lf 12953428113)) (node (lf 59928551710733) (lf 1044920335097200652) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224444023324234301610) (lf 7305793433487435923464) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 83418980840614172431630340) (lf 878287699444989976) (lf 9003056044246666379320) (lf 83418980840614172431630340)) (node (lf 105015777091751) (lf 10469670940) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974708232082422267924) (lf 1130504672546062372) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007157) (lf 8560117989505461846028) (lf 2007157) (lf 2007157))) (node (node (lf 1286299) (lf 13422362659) (lf 140753863868496) (lf 1286299)) (node (lf 4362575917) (lf 900818887158333492) (lf 4362575917) (lf 4362575917)) (node (lf 1827037) (lf 1130533261996294212) (lf 1827037) (lf 1827037)) (node (lf 141304358904033) (lf 9003074035555431710734) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 13356032135) (lf 3359035) (lf 1153052356557783062) (lf 13356032135)) (node (lf 15772000427) (lf 9371810759746200797200) (lf 15772000427) (lf 15772000427)) (node (lf 57729259987013) (lf 131955757547606) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 8559919828922833928200) (lf 15638241445) (lf 15638241445))) (node (node (lf 3154255887) (lf 3285391) (lf 8560118003799113007142) (lf 3154255887)) (node (lf 16308936883) (lf 131951596797976) (lf 16308936883) (lf 16308936883)) (node (lf 121509793800333) (lf 882790748645785614) (lf 121509793800333) (lf 121509793800333)) (node (lf 1067481769849749676) (lf 1062924286098538504) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5838675991) (lf 878307490923020316) (lf 1062957271447371844) (lf 5838675991)) (node (lf 9076653869361651826838) (lf 7527091331768779194412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748119) (lf 140754334023716) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986667575) (lf 8781695091172493295628) (lf 7986667575) (lf 7986667575))) (node (node (lf 1288081174635397134) (lf 1597524) (lf 1153055660595642472) (lf 1288081174635397134)) (node (lf 8523358271) (lf 864791189650931766) (lf 8523358271) (lf 8523358271)) (node (lf 6510321749) (lf 1130533262130511942) (lf 6510321749) (lf 6510321749)) (node (lf 3326211) (lf 828743700665794580) (lf 3326211) (lf 3326211)))))))
set_option maxRecDepth 524288 in
private def p36732 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x844972463b8c7a177c31d49338c1a4aca443c933077622544434877923621da974c6a90f9a1e52973c4370d0e115a972c20904062aca971c2110412083c56c52e183be07d296fc20f0412080c55552dd83c6077c07952db845e09f401452d9943e081c51852d7996a1e7c65347f38fe6228c96852d58036198a969c69f25a310c4231444f886e113a8f8c2c90fa21c8a8acd1f10f561ea48ac51f1a2d61ebc8f852cf886201ac23252cd886e011c22b52bd85f60f62957c33d075d38ee09481231ee1386e0908e8c9a4707249524cc38f421e7c8a8492780a205ca48cc1450afe153a484c61f0a3523365338765152d211e491880c908b4b044604817914624844054803924e24a446447f9893e121465047f7923623323adc7210226146a336c437096a14fe023845489f71d6c1ec421b8cc61efc3ab85fa80771ce434086f70df213ec01d821b0f7a1f3c3e692af0d7613f490886810ee21a0439c86e10a7e1a0439c829f14e235ba29fc3ef07a2078421b870304661cbc4848803123214fc3f7842b066a29c40288e4d1b7611543d38e25096a09a4655453f886e1d7c31a859d0f720e0c19a805108aa17140b9421b8fd238ec3f3403b8d021ce437b84fb09fa140421b86f9050e136410d86291c761fa43de87cf0f9a4abc31a81e103c61dc43b386530cc20a7c39092bd05de045401d8cdf1ade383c01b853f11861fdc40a80d501a6079c0568d2d1a120144085802880770c1c01d87f7118614fc66b8e1b1ace1e9401b92cd1b66211c19887f91a46205c0f380d480770c1c42292cf19d233243d282230cda333c11b83310076330a967c845102a0c1c9668d7b0f4a35741988d1d03ce00d406a52cd844600dc3368236a57b12cc3624e3b8fc61d9c32982d30e45086e90886810e721fbc3f387bd0f9a4abc10d842b05be29c48a68b330c5638ec6db87a51c492cce5b58203154129c635086c684370f440f087ef07d61f9c20886810ee21d9c329842b053e0b7c19a86c700a205cc0e781c506f64af41c58c171666086c53852bd9b7635741368c9a89f71a0439c86f70df213ec3de87d1257a2284151829907b21d563aa8766a59724843f852c987f61072963c7b5258b200c48c52c3885e111222fc43108bd4b0649088a29143179c2fc8506900320044504b399672082c5564fe78362069c0dc8fe6a57f081451352bd8d021ce415286f8a56b01b4039851a9a37346c64a81a11925346e0d881a71a35086610c8ad289f74ad439c86810df21bdc3f38631257a13ea95bc07f0a3513ee39c87e70c6218bc93a868109f61d9c955c7bf25554ad639c86810dee4adc3f3860b25694ade34087390dee1be495b85e7257b17e41528506a56f1ce434086f9054a1f443de86810e721bdc37c92b70eaa49cc30587ef07d64ac295dc42f0cd6124422252b9836a154c57952b78d021d9a958c29907b14abe340873909ee13f495892b50f9e4aba95ac7e72567187c31a52b18e724ac431787cf0fcd4ac634084f709fa4abe3b392ab8ea617ea07dc13d02e503de07b800f01f517563de86250f1e1f6227ac621255513be27785d509e94ab62ff85ad0c594aae3de87e3255310443ed483ba49e20ea0bdc4d30f82189c38c87db07921b7a0bac175002205ea953c22b008a1a241978242815302a400680a6a54b01bc05352a380a21142950c00b0fee1fd294fd21711d14a7620b87dca53719f42275299845a0d9412c5297882a1f5a94ac58708ed4a4e11686a704ad4a4605b82cd02254a3e3a4928d8cf61b1a945c6af0ea20da43cc528986060f62943c2fb06f147260288176a29b47248a291470f4645328e4d1c923861e9c8e951c98f5e1e948e45285827a06623eec7bd0fb94a0e21b822b00a600a2940c68309fa115a93fc923104d49f6345805308a549ee473889ea4f31d443cc4adf8aa62b7a93bc13f07b102f60f180bc85830b0415d83d891bb23fc46e52758c1649ce2668506a4e3007c0ce425b8f7a096c35686b10fb949be3588258a4db08b412d526b827a064a419c60d106549360ef924ca4d31ef431387210fb5499e11686b304b5499644d92639222205a930c82902bd492e0ef924aa4bf227492ec8ff105123ee48888faa4b718345aa52598ea21d9a438c60b0a0d20264048870a4af248c44c52558d660962929c8fb1222226a928c8e911a724a4469485b924a216a46cc8f311b1493e40188d690f72364479887aa49b183c925c3ed03e948463079210a493191490ad215112d1f5e3de87d6a48f1b5437c524592161cc218cc319124e24a443446cf8c8e1e52366c6cd0c8e1b3a921c7331217249c4948904900b20144855241879e0b4291fc0ed03e948f6117823107b148ee0a1802889a313442fd523983ae0c840ed486b924a21aa91bc43b087a17ea91ac7510ed548ce2d185470ab948c62a38574a45f0bec916c27b07de0f62915c3f1245305ac0f942198432085c10e8a3c843328a410c8aaca44f07d40f883f102ed0d4e17a8352a44b1a1c22a484992422122449c809112523d63f988f50c89488e90e87c8a44306240ed521f856e48764978867921a219a431c92910c5486e09e8028906f24a441b5219926220f6479883ca42f24a44935215924223d2909c9271252222a908c1df01de20ce1f981f4900f201c41941f383be07ca907c4d30a31) (ReplayFast.packedGroup 6 0x4cdc9cbd0ab0ce24e5c8675337896612a4865933721754dc69d190cb095a4dc29ccc6a7045a09649e58367219e426c3389371279e42aa9c5c67521a50dce02f937286db0db41b983d8a5634ac48665379835e016c9e65337835e1a6c9d552b1a6f219e495886a527314ac69bc93cb21aa19e404190bb00be1a6c9d286550ca21a9c844826321361d1436692b10a03432c25e93731156228c4738921109e202c9c59359075a067c047802b0a024cda9c5d0cb044a0d0412682ad26b20ba4152933727a14ac6131909b25624f149c552b18e8a1b3425990ab26fa089486a869b00be10c433c8d6b1ace0d049c593b5055a104c126884b10a2248c4448899115a111499984d920661bec1ad82a325614ed69da90d69227248c47b86448f071a6c21893330ade22ac3c188e712254ed60cf8d6b1ace10ac17483af05460a6417d83d906c24ed29e5c6790d464f263a286c6a6f34de435293c921964f2c86a93b30d8e19ec3cf90d2a7974f3c855803321964f2c844805d04c6426c9c68899124620349e8c1bb011d4f2e352822d279609629e7c6a509524e4a9e5d0cb06ce0dd484d9033037e016c9e5867d0cf642ac86993cd80664d1c423c847011d4f2e9c390d6a7934de49e1c4ad27534ecc3665379a176017c9b8909b275242249e19378a78f06ec86553c5833e4eda9e1d0cf0d42434436986a321aa191c329869f044a10c496988a5124623dc322874f277f1d9c869539d86621db29c5c05f26fa4ec29bcd0cf2716432c0dd805f277e4ea4844869f2782089402f843126f2023c0178ff9273a119445288ab1246239c47b8901275e1e5438480330d8e19f485547098f861c9439f90d10da61c229bcc431101a2044491888911ee22b49d7937908c94f060dd834100be4eac8198369277f43549b988a31242202c0478033215619f49ddc6c727671d2486b53ab80be10c42b58465114622a449088ff101620b49d5538ba766067c9c593b7a6b20eb29c5d3b3033e4df49d4908900be4edc9c5864d0c9e192433e867b21564ef486a90d30e9e422434f82250862433c222844709d2155c7a08ff9277e19149dd88f6a77f433c6b58d670da6434439f90d7009247c421583af05f60ca41c083d9027a02cc01453bd91324eee49193b8a717433c363873f21a21b4c9d4908927664edc86a869f044a017c21893b9124623dc322874f2716434c19881b11ff14ee645292d2a76f0da49dac1a720654ece9be93a92112017c9d8d375011d4ebe325874d0d8e4dde322873f26ed4eb686a873f21a21b4c3bb8644a753017c218822d0d4e4a6412c903306820d9c86a93330ade228c454892111fe202c41693a9219606bc9d5c08f000a060a9d4c05f26fa069c0475371a176017c2188263211208b4353825726e20b0c15690d11f2e1a5c23188a3114e2484488880b103e041400181b9011d4e9e33c86c6a74b19e49cc53a38f4e43529d0c4a90d894e7e1b38258a73b158c2b59033250b070c942537b886e4dea9cdd3490ded4e6636393978e86435a9cad0d50f3e4cac86953938cfa1b2a9c6c42f0066111c9a38553271a434c1988ff8a7231cfc3664847908e22629c7c033268d4e36019934721a619ec3cd538b8e9a1d3c869867b0ed94e262b18792a6f701449bd53878d4e4e163a486c6a7071a9c94c53818f9a435a9bfc22d04b14df60158033215610dc33e937b896611529bcc5630f314dde36990d0a6eb204444488ad25a54dce218869b0ad211929b8c2c525254dbe0fc8f96a6db074c054536b86820eb29b4d35b1d6e04747cb807704ce42229b3c2a1052e0f629b2d27921a54d8e92b88a4a6c30abc8684599849a1664428535f911222b29aec33102ed4d6e0368f9700de07e481953598856435a9abc7970f321aa427a5355888a1fce3f98896a6a7196439145858b0a15fc2fd535186d243529a7c2c725ed07ae15081eb26154d3611286930c894d2e37c93498cb21d9a9a3c42f0cea15442234599911222b4968453f887212ac29f45978b2e17a42cc53458aa6111a9a1c42f00d211fc2b79341a6664cfe99a8182a67b173c23485c8a6771a1c3365225886e489299cc7af0f52426c19890d2a66f00c40168f40a66b4c7445453338d3615bc232533183924cbe03780a486ff1abc039847686fb0df41e3837ea65b010409692f2a65719ec365532980c202b4005484d909a4c9e488881ea64b197c32993238b1211da990c011001a064a98fc00d03294c7647f882c867f12e4054433b867e0efc19d531b8c4611a42c8525580fe495298cc61f0c714c5e31387130fa949a620b9268a62b0f741ef8b7a8337010404f801701e9065e0cd8019032d4c4e115804b04794c461ce839915891dc6266851a8ed71dc4325876a8e03007c06e92268dfb1c0432486fc90bf243442f530f8eca30da05cc5210a3202e4089530d84f20ada122c68b04894c2e05880f0a6134b94959530786c60d741ec530588260dda981c13d032948ee91d83d8a603191c97fc6490e454bf62f6851aa4470adc3dd9222a5f74bec8e891c30f5a451a97dd2fb238e1eac8a252fb8f5e1ea48a552f9827a05da97bc0b102254bd631185faa5e702c407a52f18f7a1faa3cdc7510ed91e5e3cb86530f3514062808456a5df182c95952eb8bbe4baa976c61f0c6a4bae2f18518a5cb10dc30584568c7b)) (q (ReplayFast.packedGroup 6 0x21475b90bb086240cc034856b0276089434f8465114a248c44c87f5104e21bc04f802b008601047fc8f410272154c005815b0186110a437c56b086201a423288a31242236c4528923104e07347fc8139007a154c9de815a827742ec86590330ad601a486680851d6e10c4844813b045a1a9c12c81cd06820d9c7fc90d502724d0218dd0cd010a3adc85d938d001212dc85584b9219604cc7a0803906364e0c844869f02624ee486886a10e7e1b1c33d90d326ee4d1a18dd0cd010a3adc85d938d001212dc85581331e8200e404c809d0972432c218903300d215ac09d869f08ca2294454892311fe2264413882d268e434c13a8ff906620eac1a08183026e05da13ac0390272154c0f3815a827742ec86590330ad601a48668085070610c4844822d0d4e09641a0836721aa165c99988a904ea1e7c47f885721a620b4486818310de04ec09c831b1ff20cc456353bd840e16f29afc69f044a0d041b4824d21aa21449af9372a6ef3e5c03293bc8013002405180a7008e010c0e990ab1ff2432c2a98a828013002481981c7014a011c021804127ad002600490890d3e01ac9bb8f41278e0294023804327af42ac56fcff927a62b7c86553d39ff23d046b381e7155a07c430685cea78f10c40e981cd012e432c7fc856b027200d40f38465114a248c413815b0aaa154c86990ab0cf64f1621b8454a6ef04b49b740098d9a10c411686a725320964365932b20660d041b386650cf2434c03490d5219e1d3c34d856f26662294454892311fe23dc416818300124dda9dcc06b026604c47a08f97015a0abc9d6d2d1274b041499388a6a71b426c48093a8a7171d249acc67b269f1a8c36352498be217ac2c84901897220ae86587ad0f4e434c86a870d8cf64962321c899124601ac9dc46418f424352280c03d0aa604e42238183112e0866490882a810b43342808219010a1a949e790ab0ce24e94867421984324f1c0cf80850cca06e484d8123034e06c47a090331ff204f4024937b02ee42ac198938a86530ca41d742a18b160da40cb4219a176017c0428115010635ac6b393c52112098c84d811d02463e5c7a080b10432190486a93d7249240cc32a865721ae1d2421586cd05de0bc415084bc8c83432c85d805f0cca190c31f86411ad61a8c9e586c7219e1c943a4873f0cde434486987510e1a40cc1b487950f3218949a787da8433098c84d90bb00be35ac6b3890121aa4f5c81981cb249208649db46c1857a0f6210cd2f708260d6c15e936707b210941d782f107e21b0410c52498cca4eea480c66524911c362b584651156239c97b8901055a1c32924c6a327961b2c86784b30ce242aa384c4cd0a3d021604293d28d3b1b4c3754085810e04549e29089044a098c84d87090d4a4f3c855808521aa1a749e1811d1f2e49249ac93dca493432c86a82cb21a24eec217867b0cf2434c867874f268e1b4c92453898e7e434291cd25f088d021638493cf21564f1484482632136021404193cb252a433c865938d113e239c47c884f24724efa91dc35d06c64d9a91cd359252a4f3c855842f0d4a089408a923b055a0b1c16590d10d324ebc126834107520eb43cc93890b1e48e291dc11527b91c269e2908904c6426c0428115010635ac6b390bb023a3e5c058870921aa4f5c81993ad21ae1d2421586cd27b60bc417784bd0caa195c150c2a1052e0b1c026923aa7bb4ecc17753ada17643549eb903303964edc85d90d527ae40cc34f8431044a35ac6b3834106b60d849b392f7055a0af412683d910962144212892311120bc447b88ad0e8a11949d690cea7af1a7c2188225069a4ccc45588e7109e4ac612682ad25ed1c2685d82632136020c35193cb219e4f5c865870927b61d2439f92b105b64bda958c26321360da43518d6b25ee0b1c9589388a7b71b1c366867d09794e266b58d6726ce4f72384c6a30d3e10c41129033271215ac23288a51156248c47388f7113224049d7938d0f2a42ac38493d98cfa1b1a9ebd3cb219e1a8c131909b1ad6359c9c493d7084a10ac20f92f705960af49ed53d784c6426c6b58d6727ae0ea497b82c727b24f769d982f0a7b70f64958c7590f2a4ac43cc53d98d460b5c91686cd0eb2170c3cc53899ad6359c1a0835d06c64d9c9c4842507b20af497b53898d461a7c218822527114f5e131909b075a0d041d782fb0d3e10c41128d6b1ace1a8c9e58363219e4d9c9c4c2e705e20ab4126884b10a2248c44488f7115a240c9d784650e124e229eac30706520cac7fc90d30aae04e40af53d382463d02991c6a5087212b499153d185864a4a9e6c6550cae00a29e2d29305864efe08e8f96a76b13fc27c85faa74319f49d053978aae434a94ac4390d4612b494a5371a1a24cde34b92d0a56318943ed4501a19a4ac433285010d4a4f3c9cb86c68a034dc486a93372112098c84d805d0cca18fc04190bb276a4e943a286530caa1b3428093b50e8a1b3433284b3215619d49df53c1857a0a6405b8284a76b1994867866f21a64eec9d1c6530ecd4e6621587e8a6e34cdc84482632136017433286430c7e35ac35193cb0d8e1b2c86787490e7e19bc33890d321561d4425984a9219642ec9e092790f2a158c31292a908ca0ea41d688a30662067c4908ff9101600bc04753378cca08b435382590d8e1b2c1a0939921aa4dc484d92992066) (q (ReplayFast.packedGroup 6 0x4da69b48008a6cb00243d59364a75f00249d5c69125a14ea69d48008a73b4e740045381845a4e029d4c7a321a94e960878028a73f15ac232539d8f5e426a9cbc1cb0b954e563d590d2a71301749c4822d21114e362b888d78bba235c48d88e2a713017402d908920664e061b29254a6fb1e9486a537b8ea21a1c9ce53798d624e7a9bac72125394d860e885caa6bf04e40d28182a42b073490a532380fa4c8a28ac5150bf54d6e21c807d0b1e11da003c00702094d0639f86c8a67f1cfc28e4521899a17ea28ec51d0bd61482866c105103b248440e42a183960a82004c00908f24ea48665235839e485602180a4920719f49bd4455886e013422a482b8c4602e2385c7df0cdf188431c459984ae021608680a880af24a443f83ba80134334004805700f23e5c0398eb700fa40cc35293c321964eec08e808482f71a949d0405780124d6c02b415f827206942a9803d02bd04ee33690aa80af4334004813b1d6e20ac84490bb0cde05ec385807500ae003400c81b11ff216649db484b8ca21b1a2ccc34106c20d6c2cc839f02ed166634f82250b323e5c6b58d67055a0abc868873f05de0ba49b381348e1705ec03a8f970cde20ac8448eb70276015c385811d1096228c490880b21963adc85d808f006642ac33e90d708561d241d68a7126c24d7a425d0cb21764dcc99b90d521a21a8c39f93da8e1742ec9be93750b070474047417b9d6e40cc0d3882b206642ec844869f044a04ec218805702f6432c2b584651156239c427884b21761a7c86589031d6d05ee41590332176422434f8225027610c402b9235022a05ec86a9333069a22ac473884f242905ee75b923502463d0408a937d10560204819866f2176422434f813b0862015c00680191ad6359c0bd85630b0615f423288ab11ce213c0f58ff902e605dc0f683210bf61c2c1d6841f26ce1334979470b844a0d0491d839f049a0ab417341eb8862119445488ff105a229449188270272060c101834102b20c1c1d5417b8d463adc9be866f217620ac844869f044a04ec218801b001a005c6b58d670e1607ac99f836306ba48ec1ec811105ce0bac142842b0e8a19640bd8792a67f006c00b83ab075a1e64190841f0cb24d9c1ec82bd05091c2e6b58d671ff21c2c91d930b25e6183c0f9842507e20eba91aceb726fa20ac85d908900ae4ec256fc7510f2519be0cf90bb1d6e04ec02b866f00ea072c0c5818903863e5c8658ff9023a00bc0478811111222b49b9933721aa43449c087968cdf42ec41590890d3e089475b813b0862015c819866f219615ac23288ab11ce213c56f884b822a212c86a834d242b093486b82ad08561d241774adf9d6e42ec34f90cb033e240e9d5834d21aa212e35193b327b519be819819f08624df40e88ff902724dd404781231e8219bc86a856f26660d3499f466f822a07447fc869f044a10c4351866f0e1617042e186cb04222b7c626470b8d4649e43cc90d30c961b2c36384b30e8a42ac86785570cea4ebc90a84468cdf1a8c34f8225086235ac6b3834107460e8491d82f105ce1c9439f8745055a4344867824d0da6212c4288923111223dc456890308ca1c2c2b187c3246a1e4c869866f275d2b7e33e867b272e42aa415c07b10552b1e9d2933690df00bc230c461011d04ee9c6813a9057029c819463f8c7e4b42230c811111222b42188460827704ec03d90892136098c75b46418ade0d1c9a0413ba1363adc81982632112029e03b936e810b19f433d90ab26f2434a004d0cd010a3adc0048115014e1a942588641265602a405190d3033e071c0e981cd008e010481990cb1ff242ac7a08ac70183497c13a40a7801204540428eb7219a42ec21880c110560cfc053809f219612dc008802b008601048558ff91e82154c09d938310de4224035869f08ca229449188990886111c26c84e90cca433c3a286c71203194437b413b810a3adc866800901820454415809f00863fe405384b721560cfc8659033034a04ea415d0cd010a3adc00480c1022a067c0e381d31202028c25b882a9203021475b90cd001203040e381d3033e0454023882b827642aa060c1152136030448080a68183426c85d89012136030481981c91055030608a80a300863fe409c80411e82011c855802b00d210c4366872502323e5c3a2873f27a2433c868908909d219c43698225088a227c44b88e7124223f43f886eb0182002a004c0851d6e433456f8008a6ef08b492a484d909a041256fc6a5087212c423b8adf2646163c9ca90caa6a307040524adf8d4a12c4819864126564f3c36590ab0cca4d44052804300823fe49e190cb034a2b7a9a8d0ab085e434c0cf81d3039a432c7fc8551007a2a0c223889d11fe20a40fc82751f2e04b47a04641a1361a9425886cb0cf6434c32087ad21951906869909b252a1902563c02b008e4d1c85548db8086027a004d0bb010a3adc866938d0012067c46d90332706422456384b9096e432c8559351013e010c0da8ff8a6a31a7c035819f086202640da8ff9027a21bc23288a5124622640998f4100724d1c9ae90d2958f236c819819f2706422436680a90d3e4ee49c448db91b612e40d590ca91b7067c0528043063706847fc4009a19a021475b938d2176002425c84b7219642ac18d813b038e027c0218ff90aa628b2437c5630ad24d440cc413ba196) (ReplayFast.packedGroup 6 0x894320909b058e435c21583ad06821b0404f806d1f2e4ebc45588e7109e093415682af05de1d0486846c1a066000c334c13126dd160e444885086eb00243ce90d721a60cc4166c42b075d0b1e00181cf00860024037813d26ba434c3ce90d506d2162c94240878006030c0e780432176002403882c72066021c84d9379246a435425a879d2156434c19883ab02ee0d0409b9342810f0b1c819800300e200243d2808721a90b1e0048eb7213607ae3d290d50d62162c1ba93648277000c00486650cd604ea061c0092176000c6b58d671ff2160c06187a30f52435486990d703d64eec0e3903303f210ac7cb83a900da04c41958323059a0b1c36042cd82260b9c97b82ef016e1d1c15541eb80121224348843106820da4819856b26be4cd4232419983ce0342061c0090d7e030a0acc4cd0a15030e2c190cb059a42247fc8009217610c40cc90330186434c3ce90d521ae434c00181d31ff210ac1d683af06ba0cf40ac90ab096a02a409993d282b30024334803d0aae48e49ea40c38006074c00486911ad6359c99d90ab007a1aec0618341069a09241d583ad21aa0cac191841f07b20564868818103d607e49dc8f97057a28820acc3ad0d520afc93c8ac10ac60b940f58a208187000c99d90ab007a04e40e9800926864354368835d06c608940048003267642ac09c934321aa00f433581d30d2210c406192d1114a248c44c84450f3621bc34090ce8187002409c803d0cd61a4421880031ad6359c18392d1114a248c44c87f5104e1114005815909b2030c3bb486f800635ac6b384d909d21dde4378f408e9b1aa49d846d18ea2002434883ad159e0b9451281eb0ac64d5c1088acc88c704c47cb41998006432c0e98ff90862002403792ab215619ac01e846321a61e742ab90d5088e0da42c5889d0756066447f8307026e4982231cff90006432c95590ab007a0024348843108c61194452892300064aac85580090cd610c444c844509b2074c6b58d670eee0d841ad886f1e82435c27486d10e9a433a3bbc00303a64eda231c0032196074c2b1846306821dfc1d690d50ea24d5c2e444638ac6000c86592ab215600f40e980090d2210c49b4836906c20d6c86a877721ae1b4449188a508c51b46004866b000635ac6b388f711324d3422286d109b221bc7a084e9219e1a043a386f6a6d3000c0378009075a066435d8011159e0b9404f474d8d021d343b352ab808e12d4998526f8daa483a166c5830012000c038937921aa4f84001858303a601c49bc90d5045a3fe400490bb1ad6359c3ce90d3267642ac75b903302724d0c1a0825307560eb41f48323081e0f64166936e9d6f0024001807126f243543ce90d303a608b46b58d6706ca094c12c83ab075a1ab41f48323081e25ae1ec82cd0a39160e2c192aa91471ebc8654583a136002485d80030b0611fc855933b2729160e84d80090b06099484445838006160c819800900de426c40f937c90df04cc9b3819a903f08b41ba926e8b07426c7fc90bb000604e42c190d50c82422403880868c83099400440878d62021a2c1c4310c81021e1168086814f17c42cd400380123adc137909b0006017c9c490ba80073adc004826f2136099c8448003270240cc116807f0d66021e12b82c326dd000e75b8087219606ec043800921761a442188eb7091a160c2b18465114e244440f88a31242202c133908904de426c053807b00ee4da42cb8f97011e4f8c001882b855a0412053c0091d6e099c844822d04de426c9bc859706ca4f0a043c86f1ff2002475b8267211209bc84d81d1010e40cc1b2807b24d5021e75b81a700123adc1339089014e002485d869108623adc24685830ac6119445488ff105a229c488881f04ce4224116882b0006001404381830682094c15682c3020a3e5a415ceb7001242ec3488431091a160c2b184651146248440582672112023c08a93bf045a0b0c12b86ad105521be75b802f0012099c844822d04de426c437903306ca01ec12982c31f2e06c485d80090d2210c475b848d0b06158c9ef84648b07002475b90bb091a099c844822d04de426c4b5836500f64a141298ff905864dc40178f971146248440593e5033e160a9f2c0091d6e099c844826f21360d940cb496b80123adc13390892066029c4b553e3845a0d9c358825492d740cc0048eb704ce4224137909b26f243544b593e18f46432a4b5ceb7034e25aa9dec4cd0a314ece116825904ae0d64160496b9d6e0024137909b10de3fe40e890bb08621234133908926f2435499988a911fe20b42b7822d0d6a359c4b58ae1097e01449d9825704a6191c1a08457030604dc01481730e03183c38053b380123adc13393b3211121be0048eb72176099c844802f03464ef403b8f9710de4f8486a486f80123adc0d1848d0ade4da443753e180123adc2468267211208b4137909b06ce1ac412a937127bf228c490880b0b054ef675b81a30272002485d848d0862099c844822d04de426c9bc90d5266615bc45488ff105a060c1a093bd04b14de61169378a7bb16242e548cb924a232a9a2c42f0cd64d129cfc431273d4aae9ce90ca828b4aac2fd81450a9d4f6e0a085faa7af4d4c3c953b385864eca9e3c557278310bc22346d98db24f029e1d299277b094c35682c30a394eee21583aca7670b1428e53b18f9a1e4a9b8c2c526e1)))) (q (q (ReplayFast.packedGroup 6 0x1eec3e344678862119a3e4c7bb0f91052e24a814a90fb225443e4835912a20d2427c8f3109d226647988f0911323cc45f47ff91121ffa40dc8891035204644488108ffb239c3fe488591ce22aa441c90d1179220648688b290af243442b4823921a208a43fc91b116121b648d886c90ab246c42a4833924a20ca3fdc9250ff521ce49288b890a324a4428486f925221ca420c8ff108121a648888c4907f244441f4815924620523f8c9210fe1191647c86448bbb238c2ee485191be1772427c8e50bb920ce47085dc8777220c1dd482d910a0eea3fdc8810775002e3fd800a8fe31fc400547fd8ffa002a3ffc7ff001520a6340934a904f196437c482180ca4cda40fc07d264920060e9833e86ff10e41bf437389160dca122c22b04891fd621e89188fb71ef498b47d980d64b4a3eac43725451e6e3de92a88eef10dc940475d886e4a6a36fc07725211b660ef88328cd3182c92d414783c2051a320c7bf0eb90a1611782848bab1ef43ea45998f7a1f622bec7bd0fb5095e116825684ab08b412a41ef83be07ba0f8c1df03e107de0ef81f6848708ac121423f845608fa120c22b0481094e116825288a310dc2284457886e115a2a7c7c10dbd11de21c8476860b08c41824463887a153a11ec22b0479114e21b8452888b01ec40f44218c4e4dd21bac6af26b50d8e03d9382869701dc9e84349882a17520f5c07f24cd019e21b927c807701940358f8e80130f3c1e483788007000c00490bb007601947cb8131001242ec01d806b2112000c033806f03d601947cb809f001e0c6e161811283d7002485d803b00d642240338003038e07ac84d415b8266027a004c00300ce056c00490cb03924f720fac1c72549056e00184af2196002603380090f5e1e8c3d4909b21aa434c2c7928a80cf019c84d8003206600240fa806902b642ea163c071045a0b0c12b42598bc6147a0fac03b0006019c84d800902b7056c12c90ca82b74e74033c00300ce01c481981f521960b1c01d815b095e0c6a163c00303ea432c0e9806700e208b4819806900c242ec7cb86b3095e16620adc00303ea432c0e9806700e208b4819803b08721acc92a84af04ae0d0490a80a5015211dc15680851ff2010408a85631f2e04e47a08183015a20b40ad810483eb000c03386d12751056e47f882080cf40cc84482c706c6432c0d5903321120b1c0338ff908420d8c1ba90ca818304c404f406780ce00ec00181f5095642ac217847906c6432c1c180090d2608946b481390aa6052c01e889f112e2274473892111fe213c3f888290016057c0ad80c11f2e02bc1a4810104990d261f2834906960eec43f892910d21ea418b44278262044a060c0670076000c1b190cb084201cc00181310182027a210c00900ce00ec00181f5095642ac23c8363219601cc34981cd013a3fe40a5889f113a239c47f884f105209d47a081f91f2e11a42108067044a4ac2210c3632196019c01d8341069a4354357800924f21ea486941f586c6432c00181f5039a3fe40608067007601cc0fc84630145030600180470082108485580c11e81108600180090056011c8558495268907d61b190cb0006019c01d8073044a000c00480a50152011c09890ab1f2e12540fa431b8006485418d43638006019c01d84af03f23e5c1adc13126d90b1e004909b114640cc844909b0012019c01d800304b3021c9be41f5885e000c004802b008601047fc8f4102724d1499492cb112d052e01e9344810f12bc21c858706fd00ee0018009217607d401d848908fe432c95590aa807707d4043819f0012190484d803b21961e8c86a90d702770da49dd403b8c82426c0fa8087033e002485d86910862000c6b58d6702760b1c7fc92ab215600f415090d50f3a096486b90d3211210ac1d683af06c20d6c19583d902960454099813127723d047cb90d103ce02b43a082bf0dba0ba401d8287219e033c437881b100211120a5c64121360024043819f03ea0a8486a879d21a6000c86b842b075e0cac1d6835b06c209648448225058e3fe495590ab007a04ec03790bb086235ac6b3809f0afa0d8c02087411f2e3d048689337015a2294491814a86471b5437b425983ea190484d800300121e7486990d700de021c0cf8d6b1ace08b41b283ad0756094c12c8421084e0c8c356896a8c830e7404341eb80121ebc0f590ca83eb021c81981f506350d8e043819f001242ec34884311ad6359c1ec923d0db2433c437935483eb021c0cf90bb000600246b3804306ea432c1b1847908fe42ac21b933b21a611442e787ab0c16426c86b936d242a030c099801903ea05ca1bac0090f5e4ce484d82cd21ad0d8e0018043010e067c00490bb0d2235ac6b386692112190484d837521aa435c21580c3075a0ebc17d836307b21ddc08a93b921a21aa43a087cd0dba0afc3914777800635ac6b3809f0afa01b43a0851c8cd3000c0219033010e067c0388669013d1b062ef84478bc6146a0a5c03d11321fd4223814b001515f6177922d05e10ca6209922e8187109c19440878006002435a80c3010e432c3d787a30f52426c86a90d321ae07349bd84bb27760da436080a8810f030c85d8003001235ac6b381cf010e11e423f90ab086e4cec95190d30b96173c305879d0c3a43542be85208da301c49bc40878186000c0e78043001242ec34880872112) (ReplayFast.packedGroup 6 0x172c47052618bd618e2916c6930d3e42fa75bc2fb066d238600188e11d6e3e6491c84831f29313603880a491f31a8c36548e1917e000c42688e103f248b2470c8f9008e01cc05248bf989a04cc4709261117e31340208d691f1e074c7c8826524ce3e6a930c8e1117e3134426926124cf4e4428e5261808247c40998d68a3e3074c9524ac187da07ca470c8bf15823e544268f8b1f3215ac47092a8a1ab07e48184ac1917e2384626884d0266000c223812124cd22fe4708c4d109a000c039837f118a237c56081d323e204cc1be90e121d6435445f509b816a03ca81ac2fd028d2b064268ac100e623141bf81f9206a40dc3d1903e95834a047cc48e18006238442688f903a6426c560851d0d82171c366861f0e7a18e2855c73d0d89426e03988c511be426c8554d6980e2028a470c8e11ad2313402084510ee2187c2e350d78602051a470cd69189a0104001922f11c135a662680411ad13136426800324c231340e781d321ae4ac49658f231f263e2427281e726654cd630781f0a6671b040f89273168d4b2e0019261189a248c42681cf03a6435c95881f92595246e48d8d66a5973cd4818902f252202b401c84e500ca034440992632582226c31f52b180e6231446f92a51f223e6c1328f8ea54b4384913826521d5435e95290ab2472435a952d2a503f240c423d902ea54b01cc46288df2137426c9528491244d4a968578265212d3136930884d000623e46268f231f263e2c7cc92811f2a01a42b592a31f36000c47c92b0a54700e43488d6726c61192940c073118a4a947cd4c438aa6310a6b5c5eb0c6931360018d6b2472498447c884d088e4a8c33d928503f240bc81e862b0aa231323f9c0391ace1a443f9527d80e223fa816cf35206e40c4817869100ca00e43f98d669ad74b2c0e68003124635ac93088f9109a14742239267205a024447f927d25014b2e93092caa65315ac2b690c6a597000c491884d25954c9627293178072359c29d92d390d2226a6b5c00324c223e4426807306fe237c7cb80031246246496581cd06fa35ac0fc9035207e40ac315834518114b2e0fc8f35206a40dc7f29291205e02b40a5803509ca246e93280d091f323e403988c5123642b424890d8a5633e644268f8b24723e542b592a9800618ac2238c54a54b0dfc3d18fa2a54748e4458851ca5234a4479a529b9e7e079c7fb529183ce3f92942c1f92069499e54381f90c5640d2930d08924c140b6816909924ce4272940d02b210e499c845527d91ee099481b90bf24cf18ac2b58c54a4c3011c36093c508a2496e3418158a4ab18ac85e5089808e35a60399088959f2b3c6b4523f8e921b3291cc073118948be33e93c4a45b40d424190309acb358c6b285faa44f07e481b51f19f463e6c3d28f90a1d707e481550e183f240b286ac343068a40fa542c4e5258518fe31f92c2909b213486a4a8380de0652426d0e100de2a14462884d008601045418002a1c301bc54288c5109a011c008800311f207240ca50d79f2a11ec7c94a85950a4356037884d1ff300440ca4a859ff2000c4268011008e010486a80431507072404b8923150a1b0422381f1150e28f4541859f1e86079c7fd4ff9909a0044037819500de3e5c46f8003109a0044023804121aa072404b90d31232248c7fc50d580de246c56088df032a434e0e381c911ef23dc84e50d19e7213948424cc3a12e139479d4ac1998642fc24890a89237126c24790ae909b213403780031582231405180a5266204540e38447213a4264315848318aa15a485284451236420a867c61f0b99432e2d385b915c140ce81987d8a17721a42a04f978d5611da560cac11f2d42ae7cd84911f25426e84684912109422623b8647278940ce42285409ff318ac5434f979f2e111c00188e10d82213403780a3014a04cc0e381c11e7642747f981f103ce18ac5a44f97909a01bc1ba8d6b1e83071c0524eb79f32126c7cd4d6ba13a35a685287a3213d359e27292ba9987121423d90ae963f1a0c2294acf8f4e1ebc8754ac18392172a559c5e90be2146a510c2dd0d9125ae06b8028925318341f892e0924b18340f849238242049c79148e191c242f424290d892431cf4366491b8fb2229c43485410e4a1b3248cd2b30c3e0962426c06f109a244646f890d8a3a23fe16288f38d5a095a426c06f014604cc05281c126620e0c001884d0a3a111c36081f111e622c433e86790cf6143c19d88f911fe18ac7fd8f4321be079c1888b1e91ff2d246228be1189a055c79684e51fe923e647c90bd08f642b247cc48f090642a2479c8f311ef422c13290d891e718ac4708b49117a09947fe81e71e8922f67f881e71e71213608a845908ee231434786ab109a1ebc132908a909b3e6c8468f45117a439c03180ad055e213412648f18c521732473c61f0ee1002e92e800a91cb2b641028ab291c719e436248e18936120c85f48df8d6611da462c6a508ed22fe0908a68917b423485f834506ea43aa223d2b30c3e111a280c7a521c106960d28500828b48dc0a248b983be489a459c6a927ad09d60da82748f0701a43c1425b845a096a0adc04102b5030603680c091631a849a048ab8cf24f22451c4312665227e3ce8cc2912b1d048f842378c1e48fa111c223046d110e2178442849b08941264465886211923e2c7bb0f891f2e3dd87ca8f8f)) (q (ReplayFast.packedGroup 6 0x495c03180fb096e12e404e809b0aca42b405592848acb213404e8479000623dc07d84b7096212e435a808311c2071c817812109c30e0c001862b00064d2c27084db04ee214c536856b0ace159469e885094db111c54d48e1909a027423c800311ee1f64453886901f612dc25884b91fca4cfc470813794de048499f8ff521c2000c3ec88ad0b061a7c03187ad21ce4d2c271838b049a0ab415782eb026e0a9453690f521e21d348774a6f8006248c9a0856b153a1b042239273262e2a6a470c84d08f212c400187d9114e21a404e933f096e3f940cf84b90382238400181210fb2229492b8ff514de3fcc8528553007a1a8c9e086650d8d29be0018ff50f5a3fe4315838b088e29ba7fcc7d9115a160c34f80630682093415682af05de0bac20683eb054a10b4315934b09c643bc879874d21e13fd63d3879f2146147433d8a709fcb425c090862b0f5a1e9c2a090b5216e1c949ac48e18fb2229c434883f114a205449188e10c564d2c2a084e509c6330c3928b1f9e8e1e9c33c934f1e9523867fa8f3d0c56238496548f7909a03ec25b84b1097211e400190bd2152048447b8b1f012604cc79f80ad09ca4a6c98190d4963f4ca495048f7909a12c425c90bd11ee42640e390d491ef1eb43d390c5218e4e2c86447ff914e21a429c86290b9104de81d903e81f703ec09b87ff11ee43ac942922700060484426847900061f6445388690b9218a458f4f3589c64aea47bd1f125091ffe09b80fb109a4a1425790d48fe74b4c29e413781f6213423c800300de434c0ad8f3500ca1ffc09b908d0fe63ce209bc84d087e0194001843100de056c23c82250d3e1f6445288ad0b0604dc81e47ff8ffe422c25a90848fff0194218806f02b611e4112869f0fb222944568583207a1ffc25a81368fff1ffc47b4f359e6a421c257908a9e6b2b3c869806f044a018c79a84af266642fa79ac063044a43647fc8f42959f2b3c2579030959f42f425590ac81f740b46b380fb159e489c001884d0b3a10fc25d807302b6248c23c926703f23cd2567c84d08f2489c00181210f5e000c31586bb0a82230c92b814b159e07348704acf83f23f9207dc84d0b3a40b46b3843f097601cc23c8003159e03ec958908c81f7018c112815b087e206c07d87af0f463fe49488f4b02763d32567c84d205a359c21f8479000602740e381c1024218ac85d836f800618ac2ce84bb159e1abc84f87ad07260e6487490ed0ea21d343cc891906de29ec5328429066942ee3d78ff302961aec85d889aa05b40b4875884d08f2000c3ec88a710d2489c0908003163e439e3158002a05b40b4873908d0f5e1e8c841909302764252873c00300de056c49180650862213423c82250fb2229c4568869207a18ac58f502d8006213423c81c7024218ac816908d0f5e420a816cacf00ca116491687d9114e22b443485830a821aec84f87ad071643a4876824d0e9a0abc8734d67909a359c816902f83f240ba816c84d095642fc3d187a9205a431a6b3c17d269a12ac85787af0f461ea46b39096a69b42fc3d787a32132431c86481c702754d2e3ec88450a754d0e39f8a709ff7154c221491b923601bc942491b82b6027c7a1804303323fea055c12103823fec01e81991e86438c3a4934309c6246c86d80ab054a04149a2c2ad05d54d0e3a492c30ce219d486d90df054a20a20ccc03d024202b42728198a6833cd431584e50a754ce640d902f035615ac517481b80de206a994d32902b54a8679f84e5015a046c85e925525364a84021809f265301bc86a52a19e7e139401c92a094db0df49948a6ca5373cfc01c8ff72536154c068926508854a8679f80ad0236204c94d81c121a92b865708f229e5b10541ec4137a4ae018c1128195032e4c0c09b8341049a040495093391e7a00f4796533991e200d47fa533788561d04177533588560bc2999cff91e7d1ffe03781c702b63d0c0568195260604dc3ff8ffaa07b01bc0ad8f45015a065498181371ffa1ffe01a87fea07740ec820874d20794c5e2958a8ca59702b401a81e7019e0884143841b05e14ac60ad8f39023618ac8428f3921a24c5a933c8f109ca40de44d88690c5614ea07dc0fb1e893fe621780ad11e200e481b889690373fe404f48138a76034440d88c681f7139401c80ad023610bc93390370aa6204c7fe80d10086079407d5267885e02b4272903724cd4a4608a81330c564a2e79d8cc3262d499e44b8442a06f1fc409b8194a06312d4854502da18a43243a6851c9acf40bc85b928b21692b8632188f095bb182c282491b89b2138c07a82a521b524469b188f0909b2134038891091e300e46b3474d8ea21d32470c7250a8122fe33a93c0909b213491c9266909b246c7c78f9b109a3e2c47088bf00062b747ca80a9022a09947c887d9114e21a447881a103563e249b08f9891e32b842b58f9911e22c7e35d854095bb01cc1bf8fa30f4a3e440ad9215014a3c8c7c480471f2606840f384e5155a4cd456e491b83f222fc0548133022a246c470884d000640c481b902b205a3cd403287d9008e02b4453932710d20414157903b252208342a0853b0e5a136458f9038a5231aec29e8ae509ce1cec81c491b917e213400180730152029408a802b008e010402181f9206e40bc79a9291015a139448d52a9877a0e02952c047250319f422948e1917e) (q (ReplayFast.packedGroup 6 0x3f820d2c26522cd052e036813102964674023881b0146027c8fb84b523da069431f9026834b01b4098814b233a206c8fb86b71f0a011c05184ab237e476425a91ed034a41ec2cb856b0292049c31581e71536249452141a5829201b4098814b233a206c8fb86b71f0a011c05191d9096a47b404f81c722ce22f4093862b03ce43cc3458241053607bc9848a44829704c4036885308f21a4c8b381a52246238404f81cd03a6071c81391ed20f61ffc452814b113a497413a8f850d6e47dc25891bf0d3e14020a5c69322ce01b409888e1013e073481381d323da154c01e885308f2052c9e091f70cee159c87947ff8d26459c036813111c2027c0e3907b03a647b40e6902710a611e492b927f0ffe09d47c248e1834a448c42984790056011402190f3204e19dc13091f7097212c48f691bf0aa6190c9e041a58d26459c4298479026201b41a582c7058647dc35982530cd646fc1a0836520f6069446ec09f10ab003c08941a580d210bc0e681d3204e47b42b581a48d27214c23c806d1cba396c45e90f3008a159c8fb86b70d2609947c29123058e0b0c32386b304a6090412191bf05f60a6c14a83d906e241ec03492d1122247622b3c06d0262011404f885308f210fc25c84b10cfe47b48df91d90482090c14e83071f0a14242728567204e070483d8597024e15ac54645678072067c2a98567109b213444e4853826201b405480a300560114021804121e6409c7c2867710a621548b388bd84d609748fb834b224521560e981f523da41ec2a9827524be4f02429c06d0262028c02290f30152214c8fb834b224609748b381d323da123c8ec485384d612548b381d323d9213692e81e702c1206e02384b701451ffe01e855308864f0426c8677265a0a7487946938d1e1a4c16391228d6f02c4020813100da1adc04f90f3053a4c4c07a80f10e9b05ac1f8860f03e51ade036813104c2448c16192f68c7f1ebc0e691668b7b47b4130826521e6459c95387a9240d143e93280d28a1314242f1850e8acf00f47fd45658d66043412b40afa4e613342ef851881570b3c479403b909a02bc01d8f95095e02ac7cc450180d24e7a270c03909ca14f446188c124ae4b0431f436f827a4722198c2fb06690cae358825684e317bc2fc851a815f02bc01dc459007604ee038890c826f1b7407dc0b3050902be4268003015e04dc09080fa826f04dc85f84b9217904de25784b121b103ee42680af159e00ec0388479000603ec09d88ff02b6430c09b8f3e827701c423c84af11fe056c86e81371e8503ee057803b00e22434426803b095e4a140e384450a024272057c0030242000c426803b0b3a01c4057815b027618ac13890bf096e03ec86a427180e211e425884ab1e8a42bc056803909ca204c0f38ffd2606489a09dc03b00e2056c47f851d0006213401d807111fe18ac35a8479095604ec39585411186495c3d787a31ace4a2c47886d11e9504ee85993251e9104de39588f109ca1fca057c03b00e223fc057851d109a027425884ab244e07040e3836e815f000c426803b00e223fc35d80af0c56000435a809d0b3a11e448c85411536230c92b85a31ace1adc9e040af800600ec03888ff0d7618ac28e884d013a00ec03888ff0b3a091c23c808300061acc12b82ad1232150455088c105b60b5c40e8a7b149e04141ef80af015a0a2c42e88550f5e09c207dd303215242f400192551fee111c95c40938d4219e439b86c68077024c7c7884d08f2000c01d8f99097212bc25a8f9b1f2a3e4c07d8ae1026e04ea157c60f158104ee3ec86bb0ffd04de09984d909c6066c1528f9c81f7074c1328f908077024c7c7884d0006167431580ab1f2a00ec07d8f91026e04ec7c5856b03562bdc31d842b15ae0ebc1078205145e2ac40998928827718ac23c806f02b63c8c491813b1f3612dc7c984e5269504ee07d8f910f463e8c09d8fa4826f1a7c23c819f0136071c0e68f8b1f1215ac23288a7115221a498e88dd26be16f41a0834d0aa615547d18f931f4212dc34392791f36115c35484d91f3e1cac29c40fb8f5e1eb43d38f9b1f423e8c9c58fa48157000c315859d109a10e4258807309563e6c3d787a30f523e447d18fa11f4a10ac35787510e9a49e43c9891906d20d743138f8b0a3e06ac2f885e309aa02ac1d788e506620cac0f940ab9f26026c0e68f89028e154c4fb80288127000c42680fb015612dc84284b9211611e4090862b026e0abc049813321a23ce40568039102622f498190ea855f04dc001884d01f612e4055908b0c5604842589087103629b42b5902a826f000c42680fb097202ac845862b024212c4843809d14da15ac2b4902b2126071c35190830f5a424494790948157213407d84b7097211e400188f70fb2229440a80ab026e42b4090891b02663d0c056803909ca0344103934a826f02ac4268479000623dc07d84b7026e04cc31581150fb222b42c188a710d24c9c34f80632696150426c872509c2159427284e31e8e19e453886c71e92194415786fb049a0b7c9b5456580c63cf405684e7020a42c4157867914e242ca270cfe5198613942718b1e826f02ac4268479000623dc07d84b7096212e440d81370242206c42684b7096212e435a84790106138499c413780061f6445388691fca4cfc09b40ab909a11e400188f70fb2229c99388a5102a) (ReplayFast.packedGroup 6 0x46720a5d203006a3c640a5802b034a47dc0b881ad1f0a01340258049233a43cc813825f04d219dc89191670d4e0d2c1b18fe120f6016433291d9023e023c31f880d237e495c9e081f50aae47b490384ad265506b60d291f70056003401a8f19035a448c12f90f300a6013c33f919d204e06fc8df91d903621ada0dfc0351e3206fc09291d8837f0d8401a8f1900ba06fc047480f8d4a1a4e25686ca86c300d478c81a3036e41ec99191ec837f1a94407886923b2139429e87250d8d06b601a8f1906964a4c7f082ad00b202b408b8ac7237e06b404790cd101506b601a8f19035a00d478c83632646459c0df91ec834b00ac00680351e32099c137826d2246459c8798053009e012c8ce90271f0a12640d291bf00be0d8483d836504a60ab41618fe1015a045c5634361806a3c640d1883e834b19ac01a8f19093209b4879826f22ce099c8918e5d1cb623849c086b31fc241ec9d98059022e068c14d8327011e08fc406868924ae4f1c903414ba40600d478c8e5d1cb606947c2814b06c243cc0b891f704ce09bc246912322ce24348df4361806a3c6413691f702e31a4c8df80351e324f3c8ce849323b1052e01a8f19105605c48fb814b21e6097c134912322ce0d8c0d6c1a720f5052e01a8f191cba396c33f824304820fbc0d6907b0296448c1319167052a0d820a5c07b02950d860d6907b033e397472d831f07b2107c1b083ac835b00d478c81ad0346459c196902682e300d478c882b0112067c0168e5d1cb6099c137826d2246459c8798841003201fc03d8077237e41ec7f081a3015a208481388a5065a205411e8171050e0794067484192064ecc323824304820c7c14a82c107b20d7c129482b806a3c640168e5d1cb621048df88f31fc2016408b808f101a202c40a881d105647dc133826f04da448c8b390f3121b01fc35993b312070a6c193823c905700d478c8117015a016448190f304be448c03f882b2525240e01a8f19005a19fc120828701a61364481919d09ca4762481c4a908a523ce01a8f19005a23848fb91d906960494891825f00ba098c879808f22ce19fc406824324ae0cbc90386a50d964f3c256919d268e47b2470c079006a3c641339123058622f63598256908300d478c883f8d6e476240bc24304820c9c409c29507b11ade34b805f005a04942de92d08d2700d478c848723b118fe02c863e834b00d478c81a521e6097c891826d23ee09a48b3834b1fc20d8c45e4665806a069c78c41a5806a3c643499167034a448c13386648d2700d478c826f0ccb47dc14e8220834b397472d81a5053a090498986470c920c7c9d982c1002e0954142835f07b118fe41085bd902e023a0d2c3270349110e3fb85dc8653177c2ca42a7830e051a13ac06f1e81088633f824083eb154c9e041a5854e08f20ccc6a12155052e353867f26fe095c1218329048103463458242806b1adc01a40638d16090201ac0350296018c09d9122806b018c891807102963f849bb80351f0a010409980a3095e12c48f691f70f5e459c1b288bc806b052c7f091d900c6448c03880350c5647b425788df0b1222f201ac693204e079c0a58fe123b2046c01a80ad10261364272919d008e12ac228406382963f8445e814b1fc21adc0fa811523b204cc7c281a523da1a4c81381b503ce18ac01a8063237e18fc0688819108208840cc81c70732459a0cccaad124a2b8a068c693204e07d40998f85006a052c7f080ad03ce476408a819901a2467426c8105808e1142031c0ad00c61f6445288a720662054993883f0e4a033c0828221050e0ab420d82e883eb06948f686b70d26409c2de91f704ea01bc40d919d007a154c0fa84b123b246fc3ec88a524ae4f0422186650cee13948798f85008a214e14e824083eb09d403780a303ea01148b3825d21e509d613a907a8b7b16f40d2c6b70d26409c42984b5095e12e48ce91bf23b247dc01e87d9114a495c95d88f109b23e1409988e10336074c0d248e1853a2432429c6b70d26409c470813311e6459c0e9885323ee240c0d0907b26620114486c26121e5240e8138f8503ce2ab413081ef21e60fcc1f888f7808a08f2479c85304ca47da470c14b1fc202a40e488bd83f241ea35bc6b723b1002e01e842f0272002c0af46b788f2052c35b91ed0936120c24791f7237e467403988c50cfa4a94458889d8c461c2235bc4790d6e47dc429d23f24151ade23c8485092246fc8ce8073008e4cec052920703a61eac8b3469380861a4c8f681cf0d6e46fc03984af01491ade34991ed0086052c7f086b7026647647c2889d117a448c93e88531042480a45ec69323da1adc8ec889d02963f840998f850086214c3ec489d890a11ec8fb89032339214e452925703f241ec99892ab0972467447891f68d6f1a4c8f681cf00861ffc89186b701511ffe038809e8d6f1a4c8f684b5233a12e48fb91d902963f84032869108f24b44452925711e23e14021826522ce0984879829d065a08f2349c04304ea41ec03781c1013e052c7f0804304ea41ec0e08693237e01940378115026647647c2862b090602b499786b7224649f49018821114e4c9c43481050a820ab4395929323ed1ade241934b206613948ce84b70d7647da349c06f013e045409991d91f0a18ac052863fa3b211e425584b1233a4c948fb45678962028a13ac14b03f2))))) (q (q (q (ReplayFast.packedGroup 6 0x3f92863d0c721c22d34891d0c3189143ce81f87b8a1c3081c62d50c798a2316c302852b218e3fce7f988eea18f185429590c6863b0f8c11a83930639424e26a80bc988b0f9c5a64ae582d607ba543c52b1e8528a63428240905b04fc4168a2915ce08341048a87151a2b948708b8c95cb2b9c1048a8b05b220b45148ae7041a2b946228707176d31164168a2915ce08345728bb58c36102c8494b898ca64d4a543cae517122a1c8618c450dce186c20582d9176a1c1c849c7c9125e20148494ae595ca316a877c75708c52b9662f8a6f8c1a2b8a514cae704022d32416ca29105a0b945378ae4a1d71ed478c87c6a1cf48640ff4a2994522b4c62e4ae38fc619ba514ca2918b22b8c10482e5150d28a6108820d14520b94572405780ae216414650e18dce2a2c0738c48955b01ec1294a3d8d0a08fa416c82d0412080451e482d955a080c51443bb84920c8620183bb105a21dc4338320a1bb182c98c50d58c1a4c622ecc60b0e1513c627885d90c590c5e11a828d07720c5a869c3ed029207ba3e2c7070f89434617a8387062d201e430880703d143362ff90c78b5e18b2861c0e7249942ee38184590a4542de13c8290a16b133428250b38e2e043428f50ad8a8e168c2ba50ab883a222c90b8a54a07f202448f46f589aa40fa127c24f26091bbe37a86ef0cc5429630b8a549a7b0ffc3e34915922a1eda589c6131a7904fe09f8b13184d42761f980e503de058c0b48acf0bc6024401492db213304c405e4fb7a09a07e47db48038b461dec2ae88030f8d425e3058634a1271aec397506b81c241aa843c38d083942161cc841ca0f71c1c3e4506b81b200a281fc107017940f62f5850aa077052418e50338c7618d431087e8a063136c2ac502f8a0e40b634193c4a0571aec3db4ffd8c1a3ff2813c7df0c753ff636c81f30092036c0b180289ff7074431b4ff982f2075a7fbc25503d61c7428e4ff58d5a09525a5c60d03e51ece3be87c71e321eca594c1d125652c4e589820f15152c4e09f8c27040a2c4c544434f87e60d3a589cb1301ca2d32589c6d916992a261098c5a950320d44684a69883a224c48f4a558ef61f1a1a7c60d159d04fe16f813e86430d3c0fc82b0827f0c845408c2307d63fd452782d31fee1044310842d0b320b849f186cd027e2c4c1018a8914d23fe452a4b138d9a2d2c5948b131ff31aec1249120827f0fac0ef8a8d0c1a04fc0f94ff79502317a7fac7e318bd3fce4028fa18d761cd2611cc5b04222a2a540c2d31f42308c30d840b05be3fcc5438a55040e1aec3838a3d0f9248444978a81100a14ac3994ff38c36102c101821116922ed490886bb0e0e31143e4852f24853e866118fa115113f961038b4c9fc31d943da4fa384920d427d0c21105c231627cfc2f50efa09241a88877125a34f2544c2df05c22a227cac61d0b8218da611cc231f293e763b28c509f3317849594f95969a080c16f8a8a9f27052419d4f918b824aca611cc2306413e2e3838f429e9311cc0c58596984718341f581f302d60b847a48f8903a2308a7c4c61f0c6d3d262158c238d9a317459cc76b17ca314453bc3930eca1aec8af432194ee2b9a09fc3eb0f7a104431087e326ce16642168759027e0c8491d830490f3219c43c4ad38c1a2b4a53bc19f041608347a482df167229dc3068c229f0b4b1435d87b89e9308245454f43a48a1f22569c7e5263129de7a18b39159e3d24569820914ed3d26107820b14513d0e1f583f316732ce4102820115a53d0617a8249105a219c1594f3f8d521e4a791c7b51e334b144964e5d909e24c272dc60d1581359e3c087c69a7b10143be87c69987055c0f44b1f8d4e095257bc8d912612b86344823e95af3f540fc906a959f03949704ac78cb21bda558c39317c52a86027823c953b3d847bd87ad1f052a6e33f823e951b18349254a85847e08f4323800d04ad29be1008b4a94db18349704a4f881a0e8c2164a438cfe28be022824093ef12c491c4929809205da0a2c5e1028922fe024817903be07b42fd481780ea486a267c4cf07b105c629788168297155c45f403582e2052c01a8f190156448c12f892921e502ae03b80aa9253052c01a8f1904ce19948fb491b805e125c0fa49118d16014c12049038096090236ec42307b105c601a8f1902e2448c36e826723ed205e32192c28dbb00d478c817122461b7412f90f2902712b436646dd8296199633f93428a1f013c33244ff89fe0d7e026845086b31a2c029845682e3052c3568fe1006a3c6472e8e5b058a095c12a8017001a05c439f91f704de09b48b390f306be0d6448183d9052a133e36e828482e3052c16286ad04ae01fc8df8255006a3c6472e8e5b102e19243918627082a166440991f702e219fc33e90f3233a09a4018916706b210ac99b82e9022a0a1c9b391d91f0a1394056850f099d204e0a582c50d5a095c0068255006a3c6472e8e5b04de09b48b390f306b210ac481881305d1205e0a582c50d5a095c0068255006a3c6472e8e5b122247dc137826d22ce43cc1af8359102d2446538814a82e300d478c8479090205c4364490d8282118a479c589094e237a470c68b00a64f1241fc5810af617ea415c0512449145628985148ccb19fc19682428c7f19ec36244cf8cee2a121b0c4cf0a9d06fe17d837a835b19f425986ca834b01fc9d941718cfa) (ReplayFast.packedGroup 6 0x3662715cd73084e310e12f8cae8acf097c6cc442793ae34342fc85e7017e142c2f7806d084e0b2c16181311b32146421c93831bba13945f38d7304c2390412e8dbf100238ac24785671c564e0c6ee80431a62310c258903784c239025f3c1e103c64d724ebc9d70bf2179c05f850b26de32bc2f780fd0a364e0c6ee84e5023611e425884af1c8238ac81b88f093af17e42f380bf0a164dbc65785ef01fa146c9c18ddd09ca01cc21c851f26fa36640f083c307a2078c4eb8029008601146988d7304c23904458867b1cae0cf4189855717cd275e32789d711621244720538380e6011c9b184ab0c9e114a9bed36f195e03f42fc85ef24fa147a9b8c05102f14dbe9b780fd0bf217bc28f80fd0bf217bc162937b0a354dbe6cc80fd0bf217bc969825f1ae619fc9a1851e9cab4d0c72a52d39b32099c7205285824e369a213c1e300da109a932c487027d33b696992c299af127c09f4ca38bf217bc651496d8bf217bc39d937112da0b0c651d37b0a3125b63a393710e8a328c098896d1979328e3a3874526e2335c2f385ef0c72369c651812719d9328e0f18e0f1b1a328c036811305ae4a14130800299af179c2f786391b4e04a40918cd69b4f077c9b781df24c925b672882671b4d256e24c84a11ba5087e684849119fd085e0ef821712fa256c10f8988842f085c4b1c20112c5085e10b896ca6f701fc45e537590be2242722cd7704da39129b8c73b26d54dbe102821314894dae2fc85ef0a3d25060ef8937040a2502932d26514f537d624a813e9b9704fc6e5936b08fe12546fa4dcb9b9637642448dd2a6d74dac6fc536d8c9a193c014536b88fa38929b4c4850922372a9b2c4390a314a160229284a6c707840f18437008e00a29b0c47b1bb125be4b7820113154d76115804500514d6e2fc85ef26b3024c28c535583ce28fa9a9c8f90b294d360a5938f1a4d4d1e35386c68983130409f53419296167c4a44a4d819a293299fc6590dfd4ce62fc85ef0a314cce03293aca65f11a409f48a383c2077c0b945bd8b7a228a994c1e10b120652993c205138d4c960f081e327994c5e23d813ea597194437f52bb8cf21b2a442c88508cd4ac60f083cb07a206540ce81cb06f14a8624e813e8fe71fcc961529b8d6e000a64ecc9d00a6011c64b4c9d993a01146b052918b0e0dea947c4390a454a2e2fc85ef0872146a942c1e103c60904115864d005149fe197823ea4cf1bb437986628db71f0436d85fa876710dc21d85048527194c323876c851f0a4c1d9828e814f188c0538522a4cb084492ac207147549168be8efd090246924b6c21312d92b9e24984911e290c668c28eed093e466209fc319041604fc57350e7821611cc28e508587be42122d2c83f0a350c6618c8c268abb151c2d2855c9513102c873413f863204fc54452438eaa0cd2544ca89184d48e60b5833aa45b177c2f190b2a44f3af48728267211d486e8169272a157188c239852295cb0fc45724ffb80f211da09fc3191ff604fa627c6bb23c504fe18c813f184d2f961c9914a9007186420585470c0a1d944014a558fbe1c54855413f969a295462f8be50c1a1c2c09f4be59fca0e3c5f2413f827e0ff47f28319189e31728b3c78f22cd48660be80fd03fd482e2e08932a40f062c0ed4a55926629541fe861b240e16747ce877b0b82315a7cec7c71e323f8252ac3fd0c36481c1c787c3126616742e08a55189624b43bd92c51f3a1ed2903cfe517c93f861c78fe0a37f1dec85650ab882e15f27fdc205184d3f96306922a98a7181c0ab87651013168c2a3855d11a2202418e4c518c3642aa52acc5314aa312a627c725262a183435d8be5083a223c96290330b3a3e743dc4c0b83a22492416c0e703e10c6641683ed063231741728c0a97c71dac0ab90a3154240125c5c4110fc6244a558c7e50c7520b618c882d05ca3172416cc0b027e20b418c8c510c1a07cc55881d108563e22558c60d03e605ac0b4823d15a62e2c5588c4f17c61d9411a876b2145314662d821118ba0b945454c238d620952212c54b028d0c66212831918452ede20782ea96730f8c5db4319884a20b418c8bab18150c6662f882d084a2ce418c4c458086028a59ccb3918172a2c1018b4c96730e8c39283ed0c1a07cc0b586cd16710c6618c8c0a976f08d41494b8d819a3e1a18cc42506322edc1018a8a863304fc4168425171a186c2058a8b04062d341f681f318a205240b58be507c60bd43be83870eca0c643e34bb78c1a2d325d5c60d07da07cc20887e30c423fec2164425905a04fc2128b8c92270fa41d2842c90cb01dc1294425884a3f944898a4f05b221948df8403080e2eaa432c86510b64c64306860b176e31145a68c49240709e437391f7819a0a428f6c6bb23f546fe16c91bf0e0613d45db870718bd46fe16c8bb71816277e13c91ec92273f943f191bf18be24bc4028867125a493c31481150816186c16c89df13c22edc35d82790e0e1ccc15b82b30e5e07e412586e70dc61b9429d934b1892187c461860b0c6a244c2ce85c10eea15e462b51f184f21c1c8f6c249056546fe7f287e305b246fa8ecc37511be0de27ebd07103f23f5a8dfcc5f176e46763839122a2cf06341bd51238816186c3e44425884a10a439286cd07d21aec8b1839317c9438630f8708a18f0e4c18b4fe5971a316c86386e72246)) (q (ReplayFast.packedGroup 6 0xbac9928cfb050e0a940218821199e348445280ad0232079c40a80ce97cf01c416c8099264a095a458d27d0bf217bc40dc34b0a3d087e6cc80850bf20f0c2f783cb03c6064c6dd8745116233ec036813102260b2c10f82f1085a48fc2588518843f01b409881e302261d140ef82a505a6087c40d8cc725bd206e667806d0262087c0218d2103ce206c0ef8da724ea2f9c6a081a1143e331e04d86cc843f028c10f809e97cf01b4098881b1b562f9c0f38d21008632be0e0809e97cf04c40ef8a3f09ca36ca458c0851b32064c6dd80fd0bf217bc28f86790bf217bc4584aeb854a03c2458c8b10962146a4e4cdbb1b5e11fc6d542a98d0a0aa4120421f8972087a4c5c9c9040a084c4c549c992fe081c4e4421f83c2077c2f785e703c6027431a8da7043e338c575802892831a9c45542179ade09746ca4193832609ac1328d58832735741308d80810b17bc2fa808503a6071c6988193045a4de49b18595042e250446f8dca928308b40f081df03c6027404d932500524dfc1d1894115d7080c107897e843f08446d3421783a617bc0e385f526f216542fc89f726b1064e04281c703a617bc2fa821f032619e4258935313ed064e698821f08722f9c04281d315d6064c5f38217198e07842f785e703c618d4657813f013600a4671862b1bf9338e0ef894d04062622663c09d027e32be24784951c1d2bae6988085038e011c25580a3027e04c435f8d4903f2342210fcd3104e204c440642179ae635b20c9cce31b0d056e244813e810b085c0f08d99010a34ec037819503260da41b2815b1ab23324575821f1ade000c65793291ada126c9974caf8ac617e42f785e70bea35942c8848500d64aac9518d6095d71d1c6be40858bf217bc0f18aeb02b639540424aeb842e17e42f7806d00e201cc0378d3f04c235240498522810b17e42f78085195e22f62fc85ef0d2b04c428d4251a6c237e2042c217043e094434a808506ca0da40ad8d99265235cc45e8aeb014a04fc0238d4d091e338a575c26119be35cc2fc81df0bde179c25585070c6a353467184e50c562d441008aea917b17d46ca931b027e126c6c640858bf217bc2fa8d4904c234fc93e93790b36165445e84af010a147a34ac1e10bde17d40c98d4904c234fc9bc93770b3509460ad81e1032a352466382611a7e08b493e937926c6353c6a88d430d2a4a2c6a2825108fe094c15682c31cae33ca945d27d0bf217bc45e90378586147a128c22d26c6350c93e8d4508fe04fc12882c704ae33cc1568e57815a046499942518bf217bc0f1932504a202640898522843f07841e583d10cf24d3c10f81950d8e395c35383809caf0eb42158d549b3301144eb421f8d9a17bc2fa84b10972164210bc217043e196432486d51b31390696f8e409b3317e42f78e57008601141e185ef0bce0f446cc863908561d9c9574e57815211be098851e843f085c237821e9cab1cec4b682e505b6044c28f421f8082011c10f85f90bde179c28386391a071d1c37e421f8082011c2fc85e71b3202a409f81310a0e384c10f8d029c271d1433c86fa9b7f1d143664d0383f2340a10fc1f9043d366600680430bf217bc04c8e2b1c2612bc657c80d0a3511be10b800d008601142f785e71b7e02a42378d9908560b4c31c82571c5606847098d1f097232ba6ccc04100860114023896d0bf20f0c0ef83d125be369c4388d989c834afc50f4e1383560684693446f9b7e085c0208045001a11bc4b68e1288df02a42f785e703c610ac16986390226390425884af117a11bc01d8d73035638aa720c1e3022609c2715c1df0c7a4b62709c647042e010402385f903be1bdc438863d1b4d36fe10b8041008e17e42f382df05c6141c10b8043008a0f0c1e88d998dee1a04957421781823664052815b013e36fc0f181e1014a179c94580290bde09c425782169bfb35340014ddd83c2078c9b642178c6a085a6dfc5f90bde0b9416f86fd114212ac28d4d9980e603041384d739c4a09846c84d4d9b1a09847074d318bf217bc95a4d0d88fa04fa671cd6104c23762657cd2d04c234724ebc29f1451159e24c813e80c7018c7094427890204fa031c5f90bde159c28d8063084e338c4eb804d086e07840f18073095600a432793c480c732bc031856704e1310e0f081e3045a01fc01449d78ace09c42138ce313ae04cc65780638ace018c6b985f90bde097c6cc807f0d6d275e2f385f90a0a159c0318d73084e338c2f792dd001a0104657825f1b321ade47f851e8acf018c6b9842719c617e42f381e3025e159c03c86b70226141416192dd1b3201046214567884e338c09780631ae620340368caf00ee159a406c5f90bde078c08982cb0a311ade2138ce3009a04bc35b80631ae6078c03c8113264a0b0c16b8d99274240da35bc5f903be179c0f180f701e20134282450f81fa146a031c42719c60a7402585f903be179c0f180f900c61412213c9d71a1a109c2878ca31b31109e7158427195e17e42f380bf0a1611e424980671bb9143e2138caf00ba091c71589d71a1a098c9698dbf0cfe143c698880d00f201d46fe8d4d03461adc72a480d9c56143c698867f084e32bc016812503c2078c9418ddd09ca079c0d8808f101a495c40a814b01aa395c143927e9c57109c6578d731c5609b47204ca3858601dc47f8ca29c57275c6868e2b0696) (q (ReplayFast.packedGroup 6 0x3c3804675881241ea27ec4cd0ce9094630884fc843f082410f41838306094246fc41522cd159603f856483eb00f40fa48bd8b6e432a3f8c61b0fe11e0e20287829163187c2b548ab8c160562426c68924fd052e01e814a908f0fcc567482580fa23ca40ed1590f3a1e943d19156846f077c11b431b8d0e0c6a407c4b72549202e03f88de848b014c12247f188161f1a3c1c6171acd19d692d85068bdf0fcc7fe45cd81ca2b922b6c7ef24d115ae30586328a03147c2f1863289fb167c918446188c2147a27bc0512059130630792e088c34bdc03c851886af13dc27e85fa86ab0d5c1da83548637014422b42a98d024e6a10fc201041a29120fec07d06ea07f2030d25700c1086603e81fd8b124ac20dbc205185906be248813e83074da46f8847f1b9d057e2cd86390b9904e600e92d4819f081c55540998132288c0a88a368133055c0a98a1e80c319ac96140598f1e166a005c04b0551001e0318007279617bc45586a500161c0c2fc85188017024c4a0800b0cf21adc6ce8cf31c62398c131829f1b8649fc3cf8e6080af1d3c3c1402f80a6275a005c745001619e49d186c68017021435b87450cf24d3c96b8cb8800f018c35b80850132001c34289d7053e013c025927f0056014c11f8307001600bc6558ca70f5232d2017c02f00ae34b466f8e491bb206dc2a98675109a246a02bc26712b6332c68f8da11b0e4e3c0db880e805f38941338d908017018c0038685053e08fc183809924fe1adc4eb8053009e00ac006804b046602142f783cb0bea033c651937911fe1f742ca802f00b2002c6848d0719e2345467f895b00ae4e3a02ccd491a8e1e8c6a8400b80b2002c7128dd319b6349c71a895b022e068c423934c8017002c2b68e4d1bd234dc335891b00af497c0af400b83be002c11382291342261450483e703fa1eec02b400b80c234dc0058ce880c301843d18d2c80c3002c3d18cde80170164056800b1bb21ea46f1402f8bde17d42ca802b193a329c6498c8b192a323c65c842f02be154c09c80ad00c215b441289f50fe1001e04c86b7010a20540038cab030600bc6534183810a2054651807f04e100c603b831a805f4de43d18cb8800f1adc04c8085102a033c471802f000e003403b894f0062045408b88b119bd00c635b8099010a205406788e3005e3894003807f1bf215ac2458d6f006206bc02d8460800f1adc04c8085102a033c471802f1ade00c471281af00b617bc2fa93791c9a165410f80071016023c23c848b11be37e2003c56d035e016c960881d04320dcc6fc937b26ee0ab41618341129e001c0c1421f8d6e02640428815019e238c01781150636253c08f8e0e819f07842f785f500f611141b293810b220672017c6b704da35b404288150132033c10f8d1d036e12842fc85ef005e003402688ff1992391494d8d63206e4dea017c05b0d6e09b46b68085102a0264067821f1a3a06dc0178437094208b42fc81e10bde179c2fa81e3188600a46b280770d22253c28088ad1022023c08a81171162332210fc43700a2310c261902c819f09b46b684a1102a130403f93790f4635ea04cc085043e033c04c88bc819f326c0678caa843f021410f89d6901f154c426421f843e003464b421f843e32ac64c826519351ade04285f90bde203c4b686b70cf2333a4b6c5f90bce078c4eb829f0096003402985070dfa1cec4b682db02264daa575c74726691ade2fc85ef102a328c35b85ef0bf24adc40a48b183be078c575480f901e331c15288b1001a275c0428be71029331e458800d13ae02142f78cc7101e205403f80770ee1203e33c880f26b533ce6ce825f1aed331e458800d13ae02140ef81e301f22f9c40a884b8cf2212a5f3c077026922c60f081e31162275c14f804b25062f9c37e82e512d9212e3a2884b1c2522c645885f90bde331c667c80f26b1331e0428815192f23fc2f785f91946147a451c051114522c604286470d0619e43428ddd17ce205412b82dd05aa1bf240ac8b1102a32aa5f3c5f90bce038c28349c9821a012409a494f9a1209b467a48e39a9209b469d48218d7e04fa10fc21f104122f66dd826d1ab902661378098916322c46ca825f1add22c6133826d1ab120866dd82671b01205664c8261192d2036341844e843f09bc1318d94819f09ac1378c96813332ac1348d6e810b36640678099027e0214116807126c6064c10f86b31019087e042927d0bf217bc163821f0a452036128826b26d2000a128c2511c1d087e038928a842f06340ec41938e8a1a9c47140858132033c6cc8085032636fc10b4099819e366404281e10bde179c0f180990326085c25884b90c6a22f440a825d1ada000c31581bd19c638ac04a809b101a00a410f8cf4902b179c2f786351b22363431581bd1b1a07840f18ce31c56025404d880d005233dc10fc121129d026606785ef0bce087c21c84af188618d40218099013638ac0de81b31a4d0c6e0f1831a843f49f499c40cf810a17e42f7821f24fa22c440a813f019e14642f785e7087212bc62186351b66010404c9285199d2056038822d26c64a2c4e440cf80e208b49b18dab0bde179c0678439095e310c31a8db71b66010c04d862b25723482067cbe708f20f2c1e1842d0e8e49f42fc85ef1b5e033c1618522819f36646ae8071045a4d8c6d5803f24fa370c0f182570226) (ReplayFast.packedGroup 6 0x4e7c3eb938b0c4e16643cd87730e0604541759353070648443b58d09269a1c54634852f222934265e18d091b22305c5f98407056a0bd443c8fa2a73f4d4c1d19382a73b1ae409f47698d121da29a6d34d17e94d4e15b938b07da35ba09cd3530272198a267c01f0602133a6c8cd9117852b66075816903dd2b2656c8ac8a737011404f5395803e006408941398272008c08953918a2e12ea042c08505554e3e3ac8304a717080c5b642b7856e321a661c3e50c0e330a4ebc2490716275c7d142b7856e4e261078c3ca6d7183c0b4936a8f67083c1018b3e856f0adc1f582d30f660e0c5e284092706186c52783a518323e7c5fa4f199e321eda96bc2b310ce24bc3e247b3856e0b4c1f58c83085a10345e287150e0e03fc891921d05690ade6419383056e0e0c1d183a518322fd430d86bb269a1eca15bd38319062e74101840b16da0fb4527842d081e2f14383827901fe0adc433892f25ad4e0e1048afca703062c03681daa6fb05ac572891326f30f1c481536f84c23bf25dbcbb708594db613c8f40a6d703b40f8536988e602029b2c04d25e54d8e2a485fa84371abc10d5159926245629b0c5470882156260dc4030816306a9aec27907c61fea923d2470daa4bda9adcc69173a1b9c64153598d0a1bda9a9c0210036044a81ec77f0b461ed2158c3b905e640f4158534d8eca31d299cc6270cc625b438e87dca66b0c0c1bc53338bbe0962997c01f002203ca994c46909854afe1dc82f3257d4c9602080f2a5ef191c39152d986020dea96bcc87178a30643e28c82a5ab1334162851e95b30e3c1ca8ad8a5a724ac8524d4f882a353a963c6a50cc52b265ed839b15913f862d18fe09c93485c33a4bad9c922eb42028bc686170c2c14552bf86f2091c159430987720c2414543b78cfe090a15cc2bb00110ad615c83b705694ae66118ff50fb94ade7b19313214d4ac6136916281a3014c0684c03a5622f4c1c68c02a5630e141c48bda9f67004400c809e98fb012c0248334982731f46098c1a98fb1df43bf8c7c822f3d7476981171f654abe1ef828c82e700340b952a5802e003407a52a380460054078529b808235a2947c3f125094a2e38f804506694a160b5890315c94a0e38b8708a4ff01cc0514ecf84ca3b3a7c9c75f1f25497e33f867b0675496e32c86510f3121f643e891ea4a71ac43cc50938502424a918c8050e5d487e31287dc8e3f0cd481b82408e371c6c38f8662a2cf194437c51598e06448a621c7bf1885455e024804b06753ff63138ffd08c2178c26a8c96a1972bdc2b8507b8a9617ea81ec24706ed240e81b8903066940de19a868906713ff63138713099a11827fbc3370d0a328a7c5c04302e538ae2088e2a9d8709e41454eb3809a4c2a745c4110fc2244a731c7070812487c33a4e6188121c1c15b4e578d721cd272ad37b0a3939262008409183539163bf85470b4606042ba4e359d863acc1358ec89c63370c195837a9c571f8469b4e25824a3a2a6d9c6a11b65384e963888e849f062412747c588021f126fec6ad0e4535de3518d770f2937c65b58707163137a6235851c993b32743314de3899a36ba6e9c72105a1373e2f2891a98271dec6094dcb88fe3bba6e1c2fb06ed36fe1f7816f01d607ba6ddc041013d36de53886c71b671a8c3ee4daf88d236ae31185189b4f01040504da18ece0cf26accd591d9d32663118c989b3b19e433d8be69b23092460b4d8d9b92394c1358d7e91bb01b446e485580da21540514d878d721cca6c0c4630bf535f620490a49af71a8c3cc8d778c961b1a192c32507b135ce8818ecf04d242526b7c41108591f5e7fa8c230fad35b6038832a9acf022c65f4d658c4610543c78d4c9abb3fd46ae40a780f6029a6b1c60f02b1358661181eb04a601ec2cb4d5d83d6219428e4d599d82098478a4d5185fa04f419a47158e2a30626a7c78f0fb9353638987dc9a931dcc3f84d4787c20f7c58447c58efa1f12388c3ef0e220cd26a2c7030e5d326664c85929a87134c38c854e9a8311a425e4d3f8f7a321a69dc4151a6f1c4c2be4d318c4e1c2238ac24917890586313871308c10576234851c800b0584002815c8b1b1c542c64d278462326a690c5df2079347e3e0827f07b1347603680a29a2b09e41464d0981fe2f0a683c04b01e915f6313857c99ff04449d24cfb8b86076a67bc23902da0cea67ac8651fed33ce1dc82b099e34bdc00692f299d31d9c19b4cdb80f6095a667c7670671332e92986ea9993059c0b780288b1b077c31384cd0c1e163428c4cc78d121d9a65cc4af0a3532d61e783c1066d32ae0b28028994f10ec9474ca3866e0ce40278240993b134c2a74c9b85fa00a24b6c78d12d915162a28574993317c428c47578d5e1e622c6c7bd253a17ec35787570b1a1e6264bc1f319264b8264ac04b0441322e1fd8c8a9927012407a4c8fa5c207cc02492f299170fe45d64c4385fe0f62616c64b0c8e1e625f3c71106792b3e1ec923d04fe198a51bc43b26c9288e04f84be9413189c2ea49f580e2094a4ebc3b90565268605b8284930b0c7c1ec496d8f0e198a1b0c27f06c1256e381873090a7012c429494f88da1472388c3cf05551c3e38787110cc5246e1f881f291e7188c28f48e388123e2a0b8c53502e105162f881448f6710143d944e188f61382280c61f0a01069635981a48e03)))) (q (q (ReplayFast.packedGroup 6 0x4f9621b8439097d4f8e103820d12bd4f862c493c0a7bf3b8c2488f06a7bb436436553d7866e20ac19a53d58a3e135407c53d38c52262a9e8c3e71709038e07193c495e308e457853cd802e003407c53cb84563642153c165054d4f260be814903a94f1e2f685f70a3d4f0e3118592996b0c6c65a53c180fa11da9dfc017001a03c264ec23119394eee95292e0a77323cc23b4c9d879e0bfc64e53b7888a16422a7c26d04be4442141c2830a9d4ece0298450a6934cfc77193491e0d4ec63238476a75f0f1c1de8336a75b05ac0ee53a9803e004407a52d780ee4b5a9d2c5ed0bee14629d1d01903ce3dc210fc629043d4e8624c917aa73f4bac1d9536d999207ca99fd33f230e12048d7534988fe3bc299fc48d093245c299ec6850dfd455e8ab92f2854f152c15352d790ca0cac0df52cb8a9a2c6292ac067089e1f54343833aa4771a049a486fea4634e8c65150d98cf619fc19b4be7a1b2114250fc0510675014e0298be6843f18f410f8207143d2cbe3be8b2e93c718042ff89e2a453084488cc207149143661f8816f009a07ba6c0c2fd1b01427e325933e9b030f4c17f8d80a11b0cc40ce508b8c1e1412610c5b71841420e17d841506ed0a9e17e82a6a06b191c9654cf580ee33d2803c60115213cb603b8f2d10c93ff6007800d02252b3e1f78ace9f47084c103897c9f3f180c2ff8b5e9e83468c8e1848d1df533d63138cf51e5b0cac20a87dc82c305843f08ec78426081c5a14ebb8426081c59d4eb986360cda067c213041a033a75ac3ef248532ae0218cab0149395e20a8787266939261d0819c95e305b402a45b98b722bc271ac073008a028a578c5a715e126160228d1c864f0c9c4c24da18f7a0bec7964d919b2237c46d0826104da38d26f8cd9104de099471a4da19d6a099c8414d919b22368412e82691c69368687f825f1dad364684f908d04c63aea6b2cd651b2209841368ec69b233ae4133908a9acb4364783825f2231341e343876697cf0fbc026805117cd1e3638986271aca105423b878d0fb9329e23b865308c52f0e17e8165028d2b5e03a80771b8522f6108821324a909661ef89a282c32f0c1f887e10e26189c3148161194e1d2428f851d0bc6135412c82e324564cf41d6858d1a0e3324236807d117a04fc35f8ad68a6714cc6244c9ba47a326c1ec4d0787e2189c0fb890301be0f1c17e82ff0fba00a435790e70f310966313871302c20fc43f08a2704b248a2674c3c70fb9314632986470ecd22f6236847311791636115823118a105862c687e105c60b5c51383f12452178c0b08ae48eaf1d5491c46598d7e1ee22c6cbc30fc21c4c313858d078e19640858107146e1d5a260c0e709811d5e1f8812f15ca1d5c0f74c518cc2193c6744757999208ac330864f0ece0eb419b46598b1a105c628458d97860fc40ef87130c4e1ef491e87dd0b1a0fc4086810b020e28dc32c8cc9123607bc2f085e301be1d5c28c802906ea40d2667c5b7027d321623b85188b1b1c4c31387dd07e21ef40ef923d178631442c68111021e333c32f8c84999f189c3898bc307e21ef40ef923d0fba31442c68111021e333c3f083f1192e178c51b851919921abc1ba81ef0f3203d4020858703ae289a667c3f1192e178c3ab8a37190b0bfc3a88cc9067a341c0f74c518fc20fc43898ffd15ca289a32cc3f103be19644d08c428eaf36bc3ab8518982f10047d14bf78c0217fc6324bc38e26189c20a81df07e21ef417d83d917861c245fb851f0bc6134c60b936725c1305e14282dd192d2fde26a8bf697871c4c31384150fba31445e1878707e21ef40ef923d05f60f6405b82bd146e305c0b3802900ea01e403b920f0a320ddc4d085e3247622e260bc2fb07e2077c5d38c17247607ba60bc2850c92305a513c62925c608345134c5185f60fc40b583a1174d306e1068934982f09046d04bc382de2f0c5fb85e312352fde38986270a3d2f0e0b7841507e21ef40ef82fb07b2003400782bd0226037c0f74a278426289a5d3c3390ea22c62578c5af15e12c6681b8cce90f318442b8479b803200340bc44cf8c3206040ff43e58a4e395a1aec3ff18a10d4672490b6826f2fd49a982df07ca49a45e2813707ca49a431384110b321e6c38183930ee6101c60c8b9d0e2a0bd413c82b310f20d4209bc3e524d2189c3cd871926a610442cc87bd200e077c1f68a4f085a0b7c1ae84cf07b204dc14281ef001e05da1f2c2b707ca2c645f98bf714ca430c5f482d9174e1c1c16f86bb16f22eb689186e7170348c44974b1996320b7c9a94b1987ca0fb49a990c3222a4e2c9ad86fd21e90f969a9939f07ca2fcc5fb8bd318362c62598c27905652c6616f82d916f22e9c383824904f24b5a1f2cc8726a64e7c16f82d9175a1eec1f28b3116122c646f883e326d90f969a982d9178a4d4c9cf82df05b22f0c30d8bad07ca2e041c28f9e87cb1c1c1f287bb04f23d0460c4bc3990a2dac6c88b9b1786305c3dd83e504f20e1417a8320a73f2fd4803c393200d4e0e4888a3d256f4c4c2845007a6a60b7c9c183a316da4e2c85392b71542079c803538b846a2e729c1d38316d939267248858a707080457e5353856e2a8a97fca45040228c23ebca710d424bfa15bc7d7056e045493482ee8faf0adc20887d712264e0a88ad313154207ba684c23521451f5e15b841124d2) (q (ReplayFast.packedGroup 6 0xcb44729402864f035422c85f70bda229c53d8ce4813f334c2ae80d5064e027c4538e430ce2048c1628d971a02504c3218ce0813f0c9c66980d508b2048c3e087bf078a1ef41e984e1188e12ec25f80451a020b2c060806d02621c8c04f8647039e2c6412144e199a60c9c16280d5114e11642fb85ed0e5a366c133826519623704060851a864f138466980d508b217dc2f6933b1ba2143c1939413199a099c1328c8d01823342193c3d5079a33e4660826704ca0a746488cfd262604cc19380f68a1f11642fb85ed0a1d374622c85f70bda338453dc04b053a504428d44e18e4a334c2ae8459024617dc2f68c950e824cec2708e431b2e19c4321c643266113862f685f708b2334c99d855d09c223c444b92c102461efc3de8da9259e158c53d8f3f280129ee22c8d19018229ea64ac0d5280d1386032811b09c1066e14e819b026608f491580f6914f1f049ac455d81aa11643e088a71bb619fc64a855d1bbd32564538ddb1ba211643e085f70bda1ef464a87250e5237846d6c6a10e463626165851a992b3254669c459274932564538ddb0cfe374406a87c10f7e08ac3508663192a334c273873f13d132564538c951bb5340622c85f725f9229e6e880d5024650146809403114e21a4a038ddf0e5a1e946f5940b19a6214c3448de70f5636b497886b1193e099c6c4540b89ce046c29e54078f821a1414f86fea5e3048c1e28d99254e377c39694171bde074c21592f1033618a453692df0a81501622c94071b5a0994a0254078d6a11640608c9f04ce50166c480ab27490306022806d0262030405181d30975500e03293aaa67702ac28d419b853a04cc0cd4fb3878a179419681cd1f6605d409992e0a66300e4a03455d8dee1cdc9d244438a8e110c2ae52ff8f521ebc6e3525d8f5636e284cc21114651ac63df87bd0d620d9c3ca48e5914a495c4724fb3808a0cb40e68fb302ed0b163e087bd058a37f253dccbf04ce36a2472ce6b1bde506c69c48198f3a502c71c431184ae0de2091c47911ca048c03383111032121c2408dd09033329423d8c9e8623239423c812300ce0c446508dcd092637ca091c47911c203562fb85e50a0e002c28240058246079c0d880d5000a497440c4a318f7a1f9a31ec63d043e4bfa481ca2725c628c41058a7a8ff31fe4652848d1be52396472806d0bda0c442fb851a91cb01141888479014a240c21b864d0caa090c23c83c507a623949ff9425265637de6fd8b3f9bb611ec708490388f2011405283c507a6240c59f933b01a1240e23c8045014637dc00f80a506220f141e9822b11ca48d40e9909920d6240c11e5099808a11e42fb83d5014642646fbc04508f20f4c2f9822b005211d459fc479008a028c18888e512220b8c3668b3f1bae37cc2448e109baf126c2418dfa967f37dc71484851c1923964728b3f1bee11ec7064b3f891e11f46f948e59b9a37442418dd688eb4cc491a8146862311e4188940508ea50840228073014a2cfca0181d3010e239259fd405167e11d299dd33b28495086a118b3f1bb550662fb85e5005e4fd42855405a832508c18894051bb550661888479094223843df87bd1bae1e94a0c8dea8f4b1e943ce8dad0ed2379a375c6d30e4e1baa23ac311280a327a188c4390f821efc11594210cc611d4a1083110922125424c8479194a08ac21c83d507a617cc0228e35048238349989235028e00a483586f4a84b48d40e98338a8430c442488499087e11e43448ca5280638640228073014a074c5e7c7ab1b690c46a119421195a0114a1286850d12392c721847900e6029421f85f7078a0f342f283d31c22141424784e31c524cc491a81d3010e352c1bd8d2f206e36f4727834706222f3aa12d423284232b423c8073008a38d421c83d50bee0f4c2f9822b048238442478e29266248d40a3802920d64262a11c22b0cfe4b1aa10c4931c214a469bb92911015331e3df8cc6a83b1efc3de86b10f253696a0e8d930ed2368ca0f879d1b49507e3df87bd2831507621c87c10bee0f5c2f685e504561e8c6d2821b0d121ea46d1541b88fe052aa0cc6af0b0e1e4aa0bcde70f52375aa0ac4991ba11da63df832f0ed12a263f8861b15114b1e3e087bf08724b1aa09c04b053a504609792f2a81f1f042fb83d70bda17946f58dcd281b10e410d540b8f7e1d9aa04c7a50069501e27492c2a80b11e44705403a806375c2488e0ca807125424d8dd0967f1a2c29f4a459c3e1e946da48e59bd61e946d647b3917a1ecc53d82051489033e06788e50416080459f54019b921e9473653ffa7fe12142488dcca7ff37cc23f8dd0a7fb18d49784ced89c619c46768542a7f72a943738a90a7f30fb40f7535180de010c9a853f787a20f2c1bb4d739ae6098c12e8ec0a7eb0a744884c95853a3252967c69f259d119e96084669fff0c4c7ff403f807e088a9f9c25d1d894fc63cd8c44a7df4fbc75e8ed904ba3b2a9f7d3ef04d2098c84753efa142097c8804173803205ca0fbc60d03ed4fb635d838b0f714fae40288ee923b236448e53e9871e0d729e8c40b2149221e3dd8279110e19d20ffc40b03fd4ee69dc851c9c8b1864722470183be1c0294dc3e127a1133e20184cea3b304cc94d5093821e424a2d2c6230b49431e1f190c6862f0f8c18b4f9d80fa47626e7c3ff1f390c9e0ef832d1b9e0c9a9f3c64d0d95) (ReplayFast.packedGroup 6 0xce2472c2fb073e10341bb48a78a6e251244dc5c5027d21a619e81d1066d213694f862c865b10e421b832c903320644b2820112fd2066105820512bd066e0cd87a58caa1934363476983be1834110474f8cb6193429e92110df11bbe101898e83371b4c21c843703351bae30e85928d3b10e434e86eb08fa125424791a48da71b4c377869d0dd51bbe369848f092a11f423c86550c9a10e436591a48dd710e421b86eb22e6126c8b746eb8912120c8be46e9a7c625ba369c4790caa193421c86d30dd21b2c8d746e988721b4c21b91710922468a369c4790caa193436584370da645ec23f91c28da7121423d91868d3b11e432a93e68d1f4cfc24584a1092e45ca333c47d09123b92321c9ff0eca26e22dec4951de5157626e88508aa3193432f87668a7b182c1d9453b8c3e28da270c61f0bf50cbe23c86550c9a1b12114c4991b95089e11382290ff50cb604e84bc864f18c43179236844b1c4c28c42218f7a188491b421b8d4e19f45109292833712ec09f405b80b616f2091c6d525ee1bda06ac6bb0d7e3162069d4091c85027e2f685e527f900f601e941906b100f604f803d26f601fc333403d81a6027ca11803d064e048c0cd8ddb1b2e00cc33884e32586226c43480d504c636f43de853b0a7a18a43928e5308561fb206ac09f284600f419380d5023e0494685941319c1066e04f803d04ce09bc6d28d8481a7027ca1180d5065a00f4041809f2846034c262809f007a035413794071b821da427040d3813e508c01e80d50bee501c72182671b364dec359807f11fe0b0c9dc409f81aa027c06994071bfd034e04f8dcd01a60c9c01e8083097e035409184e31891034e01e809f1b9a00cc19380d5024608ac33f80d31bfe19c427192c3113623ec10d8287044238040cd872514e10886394869c8437027c6e6832701a637fc271803d0066048c33892c3112e19fc21787c10f7e08ac54d8221002a198c35382251b16380c131832f1b61066e3e087bf0d42198c4f4873d1c11034e04f942301aa229c3a18e08807b00f404f94231942290c1438dcd0cfe0c9c06a81230f8217dc2f687bd0456501c4298dff19aa19c42719331113623ec06987250e5236b470040d38f821efc34e8e010d421cfc4f48662807b0c9c04f8123007a37346508dfb192a37fc271872d01a63354478889b10d2049c29e40d3808a03542f2819a807b035401e855101a6501c65840d38aba10e406a87bf0456331c10d87a90f46396473388a701a61abc377421b88721f042fb83d70bda17941158e2f1c721a143ce821b1c79157609186428aa300f406a832da80e390a01ec439064e035409187c10f7e08ac01e832d0aba376c72384e30d56198c3448e4b0c8638a42a88e290bda179431a862b18c11576091855d1bc2190c11587bf0f8210e435586630d12505a2aec0730aba4dec333c8ff0ccb0b0c9e3455d864e138c3968045024615746cf86651c66199c719832701aa17b42f286350c562a3c09081271a26504c6734667822a04cc67380390c5633b2332c073095e029413281d31b89157619384e30e5a10e406a81230f821efc11586ab0cc61a242ae86431b46364c2a88c630e8236a22aec26504561efc3e084390d56198c34481230aba190e257813e8abb03542ae86651c72155c3218e3e8ccb1ea42a98e6b0c871d04631455d8aba1ea497f8fb31a6915766dc8fb31a550cb601e84390f821efc1158cad19661aac3318689018332dc3ce87a91976507c654403d864e1b4c394803d195a327c33384e301823234478889b11f61ba2060c70301aa504c9e3403d81821c0c01e86470d121574257832d282d157603985f71c6a11dc09888f2865b00f434480c10e061b842f685e50f7a12bc196874b0aba4bfc21586350fd5157619384e301aa38e463285571a563ecc92e432d864e138c06a872918d900f6060804504820a7404f822b065a011412082870bda10e411585e50f8217dc1eb821b0cce01cc19384e30dd623f493d88f11e6a33ac01e87a31032331423ac4af2469030602283270e521b4c0918ddb0ce2138c23a824110a60a1c0608ce088eb01cc022843907aa0f4c2f9822b0d12157425784751c6a00a409986f48abb392c1938ddb09c60354714855118c9089634786a10d461a9c7008e051b161b4c3a7822511e9143e0378cae89c339643ce941f00690cb63d2940e864f027c6f994231c2202b404f8df32846384421c87c10bee0f5c2f685e504561a2410d87691489034e3e0933c815b38643ce87a91c3e507c706409f81aa027c0568cd908b217dc2f68a7a815b03542ae809f064e384422c84e11c32501c0568e1501a62a841968bce81a713a470c8d250aae3192056c2870aba027c1938e110cd6048c70a80ad1c2e1b4c393829d19b213a4060cccb266102b604f80ad053a3362056c09f1c2a0a1c2ae83271c2219ac22c81230bee17b401c84e92662226c99d92631b1e099c1328ca51b6a030468280ad0232034a270c66b024617dc2f68689280e214c70a8cd909d24cc444d88fb0a1e0a1c3758e172676363c133826509c1143e3448241109a01146da826f1949138665292a71b690c9e22c93a5013e19fc538873d1c45027e669866519a6157404f84e309ca0c9c06a8459024617dc2f694070e824cec7218ce51b360a74429941304ca4c4c3448d0f1b82))) (q (ReplayFast.packedGroup 6 0x3b7a02cc0e90a0d009e249813e803b009c3a080591422435402c8a11003a182c013853d0e724c6200ec9ef003a009c1708304803b265401383050c9a007400a8437004603e4167873f11fe09044ab80c7044207b427182248443005432682410cb61bfc01180f9086e08847b9430593a608144ca42259ed23d3c1308f3c844308841128261216213947a34225a32213947be4221a21613947aa41ed802a19341208003086e07b4144899f09d2441c130917c83db3d441308f7080b3009c38b805913c61c0c11081ed044a10e400e843b0046044c28d862319410896167822512c90b3e1728026844b01644f1822103da184c38191231262226431682250b3a0cb2112c62d0d3a04fa110c8ad004e0884172896484430884292813f115a009c21c8437013a1cfc25f4221915a016401382e518b107b601382250426275402c89f3002a008c3a082e505c225644d480f50a5a03247bb419ba28e44b423f91388307177c2cd414b9dda10f477c4059840e26544dc88ac804f009c167819b02961da402c8995040225da02cc1830f7a0c9c0f6853d0c421da432f85c5027e088420885990dde0fac02c86c8844308842938983040a2702110c98f040a272a0c1c7690caa193421c84370bce2b8c40c85c50d8a060c09f41ed8cb6193437086f70c16001c110414b859e284401387bd0caa193421c843702961f3c0f68a45114e27a434a813e8297284432d864d03da052c37c8ca90ded07b650880270caa193421c8437192a1ba462385310d8e23f409f414b804e0b3c3de86550c9a10ec21b81df2116154445389e90c4e1c8409f923702960b7c3d28964829710ec21b908b03be196c32a8439003a008c02c8285233e4704904864307e2368493691250fb2229492b814b205207b47c384e513dd009e167819b065e009c18283b30b06312450845838caa193421c84370ed2188440c85c50d8a04fc31c860b00b2469c8bf847f23990ece1828027065e0b3c0cd87cf076618c43f743b38f7a48dc03183b300b10c161978304887b11fc78a43058cb6193437c4027804e0c1421e8a10860b0c1419793190cb6193437c860b00b2476a182c305059e009c3f18c94860b0b3c3f18a11004e4f8c3268655087210dc3ad8304887b081c4ca4305859e1f8c3e787cd033619543268439087a1b142e3859b03922a3c09f40599432269c37389ee804f0cbc32d864d087610dc3a782cf0ed20fb4208832f033610e400a843d0046160c2e785c70c4a009c07a81ef038a07442cd87cd0859009e16780590c4a0fb40ef84110f7a196c21c8027002a10ec32f802305b20a1428d83d9060a50445724583859e1da42c18935033619543268439086e172431286958d8e12fc21c843b0d2924d632a864d0f491d6e04e89348b07066c1978015004603d41f686550c9a10e421b86c70b0612fc0e781ee865f0b3c19782df0eb524d636384be915b08444ab432f859e0cbc3b487ef086e4614654865b0c9a1d6c07286f71eee476c27489ee8f4b027436393e4865f0cbc3d282df13150cbe3d282cf03360b7c3de86550c9a10e421b88190b8a1b1409f8183065d1e963ad82ce8ddf170452793568b0719543268439003a005421b8a2288bf03a493a42cf88be10e421d86ef0f4a146c30f8a11188e10ec21c86ef0f4a146c30f8a1108be0b3c21b86c10a0e039c2c147a5859e195432d87230c9a10ec21b810d19221d3e37c908a8ddf195432d872308be0b3c654874f021a1bbc4a8474f887210ec21b86c10a36141c30f80e91422160e108895088bf195432d8723087210ec22f85830d2308445084583859e195432d872303361c0c2ce86550c9a10e421b85830d222564891861b125624b442d886b249e1d3c508861f0c1617042e2894b12921b144a1877b0a8e060c35c8571167e48da3a7c43b086e318c3a6908b195224f4370893912921d948634691887210ec21b810d0d82146c283861f01ce284416c93d28b0710e421d84370b060434360851b0a0e187c07386e88b0724d460d820114221d3c49b42cf8caa196c391843908760b3c22fc61f1b110cbe1938cae859f1e941978a110caa196c39182cf114e0b645088439086e04fc47e8964859f0cbc32d86550e46066c21c87e7235a475434882cf19664782167c439235a0ab432a843b0cbe1e4c3ca85630c46162c1a0845f0a3641a445682cf00d2160c12691169967193432f879d0ece477a197ca1113d20cbc3f38caf887210dc8c291ad08fe47524f4c5310a4a27a2573cae70631288e3638a22995310ec21b860f01de141a650c6130422448c9a0884c992b318c5084c918cb6193421b92a3191b1be428448a7914e254429689e898c7081c1088936914f14ac4534965841a084c4b24c1b8422306a62cc21313811b2632a864d087210dc8cf91c108fe1b248fc4c498426274a623c207131d1d6e3138439003a10ec011875b0a312a3e21c8437151e491423f8bcf891a3b82547c439086e45bc11491a482c3058469b4a7b8b8e1b4a02cc625087210f40c68058948b077c307923694870e7c2164225887210ec3138224946f04b40ea4a218c0e27fe3b29232937310ec21b860f01ce141a4bfc6bb22b925be16d87e692bf09046c848f187d223c247ec09d097d20b6307882c91f70fa41d28913078e0b7c38f48f5813a0772478c2fb073e) (q (ReplayFast.packedGroup 6 0x205a2b4c01526d9142e00a8ace8a0b005464e447d802a349a232c015193510e600a8caa86f700546644379802a4ce21b9c0150e350dbe00a870e86c7005467f435b802a25b21a6c0150bdd0d1e00a926686570054835430d802a4272163c01525b509d600a86628053005401441f5854a504202dc0330902016a0c9c7e7056d027e0e2836e80d3027c03481f50325086e03881c9035b0cac1bd8252832700f40d681931abd06b601e826b04ca356a0c9c26b04c23612060c03d1b8e35e412e8da280d72fac5bd86e717f101a6035803d1ae2027c6de806904d232b2034c09f00d2030493e8c4d035a011c10d813e818300f46b88dbd04ba365a034c09f1c2200f46b88dbd078a17b41e685e507a601a40e081c9066a34bc0f98e290c6a0c343158be1164a375c0f3837519c2393c8ec8d9706f20d145e9406980d2027c708803d1ae236f42fb83c50bca0f4c06087470e82390c9e382750086011c02083351a5e07cc6ed850519c20c340f384e3164103062f6813f1a96027c708803d1ae236f41e285e507a603046ed81931c5218d40ec862b10560cdc725830f17e607e429a8d0b026229920c9c09f0bda04fc0608ddb008e00f46b88dbd0bee0f141e981cf066a34bc18681930a3609d60988d1c8327352c6de83cd07a6021c727837b068e2f5a060cd4b1c2200f46b88dbd078a0f341e9843f091e086c7148087039e393c1bd83351a5e0d1c1868bd503f214d4685813114bd02b6250813e813f04fc034806b03ea09d401e809f1ae2365c056834d04be32b2056c42b1c2217dc2f685e50f7a38a4247849d1bae376c6568073008e18d40c9409f80d202b4215809e815b09d41a680ad058e030424f8491193d0306a0a8ca4815b1fe4060849f01590d362fb85ed06b6147a0c9c7ed01461d1c0998192858f1efc683427588561d0432141f580d207d43a082c484374ffc6fb41f5a74a06b6332937a8327142c228415f8e72491a035d23f00d300f46bf82c71c121a44729821b1a7201a46f7867702be38fc23e81f5112e4b040c98da900d64b3c9b985630da639b20c9c193058e38243488e5302be38fc10d8d39007a35fc0348def0cee11f40fa8897258206b465f855306c611943688d570872312a0d6c03d1afe097c1b98da90d6239b20afc0690d3a19d465f40698d22394c1638193007a35fc2f685e50be619f447c8069035a1a9c6d4825f197e4aac0e9815e80d300541638e090d22394c0c9867d11f239b434d821b1a7200f46bf87c10f7e17b42f98e3f0b2215a4374806913b622a4331931d0d4e36a412f806b197e011c13a8d57069a4d7a374ce3f058e38242418e2288cf119c42146d38f7e1ef4351879288cb17b42f986d280d34b3c2328da900d20d8c6ab46d386c61ac42cd46c9891a04fa34ec193058e17dc2f6835b0a351a461638e091c460c4e242813e858f00f46bf85f70626394c130826d1b5232fc93e880b0d660b1c4794313843634e43488e6d032600f46bf85f7078a17b41e687bd07a61a949958e6b067a0c4c34e8def0aae2fbc5ef879f1c7e4c8c366877d17a20e0403f9293216620046b38a628d3b005469c803d1afe39ac18983d3078a0cf43e087bf0cfa06b43318e3f0aaa26c2348c13f0d3a394ca0f8e3f279e1a4234ec193007a35fc34e8cbf0da209846d4469d807a09b46bf41939b9200f46bf819304d232fa34ac3cd07a60de403d837a8cbf010c03781c10141196e3238792832700f46c6865f1b9200f46bf869523b2064c32d465f9b9200f46bf865f0d2b09746d4465f9c460f341e9927d0cbe394c242849b0922382471f8def25564a4232fc5f70bda206a10dc03d1afe197c6e48d8d04d2097465f8da900e2010c6b4819323b248d410d865b1c7e1a466f7848f1c45197e00a803d1afe1f043df865f197e09b412f8e531b5208b435386630cfa19d66f780271c45197e2fb85ed256a485232dce5f1c4600f46bf83d50bee0f142f2850b19de0aac2738289170d195630680e7105a133427bc50b09ee49ca326c411243d190e3de87e88b9f005406f896a8b073f9c74b81a11d4d1546008931e8a7b1d4499a453b8a7614f47b784e31ecd14f627384e922f514ee8e28f7b09ca46220dbcebb036e2d42291cb090dce2daa110c3dd210d005611080148a0711048c0443d8ef6373a00aca11042600544e9443b8fee22ea21cc56f1cd90cbe4268674859f18842ea40ef8fd24c6200ec5e50bda18e200ac01d05be005200ec2211422318c00e80150c1e03bc167401d887a0cbc4a880150442284400e865b0caa193421c843b0cbe229c4a2860105a604e449d852311e6189c4ac8707194110f61108690865b10341964437873e4a1a1d9c6130ce90cbe1708014865b0e7c0df43279ab2097c1369120860b09bc1358ec0844b4a7c86640af874a48e2011c409110d005605782e50046005449a80af844222b450840158442284460d80150442284486193e28047005400e8439273e005401186e1044204fc00386d3002a089428192370c46171a011c01d087210dc05740158442005421d801d087214643118a7b027d005621c801d0a3a4bac011924b002a5042011c0230872088450886550c9a10dc182875b27c50c161728023887200749758015004603d4167c2211422492c6314225803a10e49d24221803a14ea0f6c485093e) (ReplayFast.packedGroup 6 0x14fe32b801b0ff224e498c863b013a1b042e084768a13009400e86570c9e1e6409881330d8e221c29f85090cba193c2ef86f902b114fe32e864f0df61e82284c64f0ee224d429f8508926b197432786f8910f19743278013045600ec40d90ed110e1ba49e28c8c910f08ac001865d0c9e1bec87a89370e5a279a3ccc0250cae193c116822b04b31b1c1934025803a0b94012825921aa1e644e747a18f4209848ea8f8112b247e23d0c22d12c5163612e912088eb0e4c98843cba2c6440c13090a684b30964012801d05ca43743fc4259803a0b941718013004203e41e5888704b10f2e012858d045a08ac7ac8f4d04c2097c7c08e850e7e4ccc1e5851c84b3266c4be80cd137d009600e858d0e824ccc12c801b0a3a04cc1e581f108ea4acc327853f05ca1d1c0ac8013004a1e8404e88b88f43006c23a8799138e26fc49a853a879700741728657003624e43fc8f91079509662c6874126661d24116822b0c82007417289cf04b21e661098a0c84b31f7c00e82e304b2286c105835d12e63e44502476fa236438c12f8f0a8b1b254c49f801d025e04c4172822d04561e843b7858d212a3b0449b82630f32429a2c6c01d05ca04bc09887a10ede254c171822d0b1a258e89291171eb2256614484e71339163600e82e5025e04c43d0876f12a624fc12f825d0b1a3a147828f1b09ce1e624a9c749127e00740978131045a08ac4a98d908f33084c102820b13ca26444b38c0b0f31254e1098205041628344c889730c1a2ca4492493f803a0b944e7493780063d3427390f48f4308b411587470e8a0c9e1938d59212a099c876476f9156056430787f88ed308b411784171ba51d460ef83f324791636116822b1b221d2476e41398bca179c91e40c18e2634c200ec64f045a19843d0801d085610a4211876903be48f42c6876f0ea2030200ec76912a600743d082db0272084456989ac82731e844a9801d0cc2193c32e82db0cae04e407f83ed03be08b41158fb11f4a346412e923d083e3ee2456c3ef1b411f6689a915f0922452a00eca15003a1e864e7820f12a51db61f981df0fda1ef4456923c803b00741f687698f42254a00ec953003a0844506401d8eda24dc4a9822d04561f6491e85e500d21da416592b3274a007425684af085636423b4c5f70bda1794959801d0a3612b421584af0ed11f660ef87a08edb24dc4a9865d0cae193c33081390eda03fc10889590fb21f8c68b893e8fb3197432b872301fe080c1048963247a077c3ec8d1092c717940348d130e0e25e44b0c5c52565256607f86610c9e197432b813919c624fc91e872314261c1c689476d8eda08444d6476d8eda197432b87e30e46080c4bd81df278e48f23b6c42d04060844104897b056e25840ef83a50eda48f43a88e6a926f1984327865d0cae103c09c8411081a108c4a98937045a26ec4d780ff04923ec24a5c94b1b8209746cd4957845e08ac1f982aa92a34ddc9db45ab9fea308c2ea43718ef642942d58f1886d70dc41b583d8884b0c04212494d8cf64d0a225c60f089519de0ab8a208ccf122c3334229892208a20a2c5e90289143e021850e886f103421b403f8cee00fa0ffc61b03fd0d863788360929700f46ba43b58802275a158c3b5056125261da92be928b20349d9456987e215a24a1c3d11b0117d620091f087630b0c96a4379882a0de2184c3b1061105162fa8144908300f44204641870637c2181c3030c8124fe11782310f7a10441ec493d882e0f6249cc887127124ee2e2863a9273258c4be49378cba195c391864f045a198411587950d8e24dc3be90fb22520984900493793561c1c8f64935938616b44de466588d2199247ec5bf25651db632786611fca1db2456c357084622b41098211127d22b64e3820f12990d5e21183bd045e08ac1ab82ab01ca22a644389ce8fb325ec4c68707132d0d5e15283570cba195c44a84230036147499988a9026a3e8c456809d08ee3e443ec48ad8a3a004c00d80cf014a12bc48c43cd838e074c2ca43cb813a11da1abc65d0cae225421183cd07960ef4097822f04560aac4548357132122a632e864f24221bda453c707176922965c0912286af079432e864f0dee3e8c99384cd004a198493a861f25de0d5c28c857b08c50e0611682310f1e06341c048978a4e04fa443c205132121362e284769087188452a482b8b7e18ea40cc8191345206e32b864f0d8d206650a86e713d5205e35f91fe90031f9486e47f99f461f6699389888f9f1f3c0da81bb037a3a5a3e7c7cf1daa06cc74f47cf837206c480047a58f4a1f3c0d381b11fd11f3e3d28e9f03423aa23d2c1b5037606ac74847a1840626423ccd2ef256618344c0478b8f161e64809849320111e66240848720151e2e74d8e9908f63a723b4c22d27951d463a889b48eb71d1c69b47518eca27ea3a7c35b252d1c7606480c7161d1c6e38d91530f3e459238dc7a10f4e47aa38cc07500fa1b02387d3fb14a11bbe3338ede81e7005c00680f28dd3188c234877086a706041c3877f08060d4a36ac3dd27d11b4e3638d908da31e2c3c282748d6311a49e1469d8c421f8c20885988d3704cc6c846918e3a1c6413a467581360254014466595664c6a331c4850a7221149d545078daa1aac13a444b889603b4283462b8c1618e2269c62709a61c6428f45ef8f3236843c94015802a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a743b9857111aa232c3a889750ab62e2c0ab89b690a3168c4fe42598ba204fc42888a913fa181c2d0825890a31b4c86e88b5115222542ca842f086627b44c98a8d017e13b442888b6916b1b4c4fe8605126922a60fb8a068da716543f181f70ba2281c3698a1c912b07dc2e888950da6281a44ac595112a17f45718a1c912b165444a87e3143a07dc50389fd0b46096244ac5d113c24c640fb8a070c76167412c860b13da149c50e85951c56285a428c43508661eec30b8850907343744f846d393c2102c44a46558d721ec212cc7bb086a10c421986170ef64e320fbc2590b8225d410089930b2a19540fb90c313d9195632a895483ef07dc2ca82590b3a18742e889930c1a2b0431c81490fca1b4c4ec852713f11b4e21784350c0a156c4678883126e285a0fbc6d3132619542ca82590b3a10bc21a84330c1a2a3456080bf029207dc4a3843b8c0a13b421d855a83ef16542e884d907da07dc217834f21aa1f9437e917f142e1b9c4d246d39326165432a89ed2186255232ac2590b8208244ba45958caa274212cc61d04b219544e885950eda28722cad2ef11521eec30d86d3125620e4205861b0c3a4acc2f087c722461dcc381859524322462454c9930c1227b232ac655127227b232ac655127e4bbc2ce88b5040a26644548986927f082c97785c1116a08144ae4935a1ba27b245ac60d0caa24fc50e83ff112a281c7c889568cab24e44f686550b3a4bba32ac9570caa22d44498935242226941ef8fe5136e0e3c1fe841c8cab24d449f89590d7217442178431094614d432a895492b3176450b4953809a489249cc939142e25644a9902683ef1f541af81f6912b16a444a495992b225964fe85d112c716c409f495992ae28744548a071f22183449a495392a6287449a865d1272285a4a9c9530b82255e105897492a716744548a0692971144227800d276124e649f8939126a27f435c842f086218142d88937094621fc45d493f8ba204fa49cc5d1112d24de2e889e10a4e10bc21984eb09da1b9c05f86d9134924d61028992921716fc46fc7e90c7522a61ff8895886a10c43bd90a50c2e432a443c2fb0742237a426c83325a5206e2f086b09033232c2ad479991a623223b4c469249236ba2e9cdaf0f9a4c6a2e8c5d10ba6187c959863b0bc217f44fe87690ba610d421989d10fc628742d187bb0c36281c419931b125635223a7c78f0b2d17462e88a070c3a174c21a84330e9e20644e887990fc628743dd861b08d24acc427915925d520662e88a070c3a1da23fcc09d02691e662e9863a8ba3186421a84310f321eec3bd857111aa174436947998ba62874310876913a21db63f1863a8ed3174c1028259132518de3f186368e9f17f431a45d18e9e17422e9c5c50ba625d23a7d24f125a4f422e9c5bf0e9e281c2ce86190ba6082c927892d0ea217f43b489c515c64f4450047698c0a181c4e889ed1326430c10489548ea3082c465842f086a27f44e8855b0402052472d89928e9f16fc3a78619140d1d3e46a859d140e174e21a843102fe15ca2b0c3e92579157e2af85d30ac11be63138d4c891b458c78a8263224112062469199090246f2246c499091a45e2299c53318d11b4e2198435106517462e985d10ef615c2368c7331216448a348c079118919d69d78dc2896f011c25b922e8cc30f7c20e465d8c1a1c2a32bc2810179193e1e392408c87187c9de45cf825a36ea009c0130e9d15a600986748a0f004c283453f80261a42285c0130da1142600985ce802b004c00a443980264b1a1c0c0130ad10dee009843886f3004c1bd4373802650321b7c01306f10d8e009837286b7004c1b7434d80260d8a1a3c01306b50cae00983468633004c195430d80260c32166c013069909d600982748053004c01442598c1a18d2118c4af0d8108be2049222845b489c116911d04be3c32116c26d04c23b2a115c4b90c7504e61f884c0810b02fc492402584f23982010cf63229e139c8b4401d86322b9c8ea84991e09006e0738d628027009400e865d0c9e08b412c80130266006c01082df0852108c37c813902b22064031894b24790086012825900261fa400e81310ea222a200dc01d002604cc0988259004a195c3278661046210ac01087bd0ed2142417480850a16007409887690a1210ac32b801b0fde0b341d4809d03a60e0423b8446810b08bc11583c30109008612c842b004a1fa2009c259004a007400980210da610ac29f810d0c860d3c17446d38cae193c116822b0da51d463de87690a121d441744643803a0434284864307da04e492546438eda0ba2010c02504b2008400e853f021a142432187bd247a10a445446438cae193c116822b0d8e4e646c84509803a108c284453f804a0964009853e86af0ebc6c84021845a08ac40d8814802700741168013046208ac010812f103620546c8842b0f321fe449c861f06ae213407c864326cd213630f865700364bbc3b885c110990d5e00e812f0cba195c009802106ae225438480f88f3310ac00e812f01ca0ba43b487e88a130d5c1744259804a007432b864f045a08ac284813304b1142601286570c9e08b4115850904b114fe09a801c8a131e6400e850905be04c4908853e8f33009432e864f0dee1e623d0cd732206429c12f8edc8f3314241158957004a195c327822d04b2007428482df0262) (ReplayFast.packedGroup 6 0x4340ae47358e6a083457747358e6a2832507d3eb0c59277e1068ac28e6b27bc10682e50c2a2bfc57a852b0d76433416f93eb0e6922261f2813e880310044ef44f18c02226444484f0941b083484c4a0b85be266a503c38b04b114b6295852d14b528163738b6e940714942968a8a9403019c0a546ad8d5a336a39ac73513fb1b9c55d49fb93f6031c0648b0293f7293451a471d8e3a292c0668a5292cb2d4c2988b4683331cf40cc450787062592199cb890a0d0c96199832492b30e944ac4561881a15824f0c60d12c117ce25590888b9f01b42e741458be6051210dc1d30435001601680048ccb05744f086a90cc927e61f08b54886711a4138843293e31c0c4f849f382a22f624f8c6e70e6127be10984d693db484c4f5c3df2591135e1068ada8507135c1414507a602141a4f4c81d23c9279e2c8818d1aed27962068a4293274e3c4c949e3954a467455449e188d209c4234862302ba109455987228db72acc36d851c93b311a44ec49dd9e0a41a40d1901c8f231e442cb49db860a3c524ecc5c313a1275e234859a861f0c3c7ff49d5a6f635843a7c18d0e9d274e3128d4e93a3130c25e867d14e1273e1ac8cb4939702ac67a46cf8c961b3a4e3d27d1ca91e462a487948f1309f405e46db8db637f2181c549060510ce31184250a3a146c559859b08661e44391442588d21b020c7c18f08490c0e3c483029203000c4808ed304be43f2480c26927e5163602392e687970f2c2c6826504d64252246c48d12ca3b74133910290cb000c432826b04ba4442432d14704c243f22c6c58d21d9094e323890083334c040cc41eb83c249da053c1eb10ca3fd41298c23014d1c8e36d8722938b4e547fe81768dbb17dc6d780688a6f14dc2968bba852b00f41f582950db9125625084951dc1270e25d8047098527064de834c928b113c3438944937f16bc5af40b98b8602e2393d1d50e4e476a4dec1e120f526ee023805103ad26e6266851909fa14fa04cc099148228b40a78a62927b19f422b427b8f7a09ec49e49b78e264baa4dac3f303e526ce77e8f010e4e3bfa219c625086502e623480b8832306440c7802893634c3c5ee43298bc20ca24b2c965091926be68f86f6864b00f41924481a48a08a45e7916e829712040a549ad81b626960c589a492f3036c4bc499b840e08444cd8a4893571df41da49a98716305a326cff5184619324d3c525255926960c38028933708444cd89a3841a28ca4cdc98f07e6255c4cd922b02d60e941538ae50bc2177c06d802903160754038807311ca166c5d383c705fe244c97492ea9337084454b899b042218549088a9114ce2a942d78765133f14ac86688ed133b0e4c7c2499b85c2263a4ccc765132f2c4c3be83871e4526560c3816303b10ece001911104ba451a112c225076526462e1899093270b1c1ec4991805215a4903498f842626361088a7c817302e40c58c98931716bc61b4989803200340bb49879d6642d24c1cf751eca155c79849818b621d943dc497d803211da184c85b061125ee18093668617216c1ee83fb04f20c2c9ae497981d600a24b9cc3b0efa3002454c36d0eb2494a44aca9f12f622544bc8b9911523f945f8897307da31c488a876b046a0e4c3b290a3085643e24bcca9f112a25cc4bc820315a62d9a4bcc97305a62a7c4bc897b84062d9a4bccc7f153e22a444a897312f232045e087072422319c297860d12c2315c35c86d092f30fac3de841109ea1f8c34e8a6f05c20b4c5278c2d18462d9c63f8bc1268630549ab86bb04921d6486e8d9526ce319c0638f5292e725cc61c4895912a31ea413c64b104d25de343924292eb118449f4973841e2a7a4b6c3f315b125ae06e924c8ffb1ef426684210c4e43bc2fd44178ffa03b20b0c41702c125a65978b6892cf1aec1c987b892cb09bc767495d852a0a6c1ec495982d607624abc16901d64fe24aac141239122a64548af8928f02a46c847698f7e4a220a3c147005119163b493c481db03b432247fd81da1ff249fc8ab205a49d249cc0690a2924de3f190dc926b105445ac7df1a6d22be1af87d5124922a61048a9e8bdf310c2f7489584222a7a41ccba70659206635d831d072643ca3e4c23505151da6008846288631a1c22740ed81da081c2184751817e1b840ac46d3882a1e1c3ee45d1816a00a2076c0ed08611666313859883ef183c0ef84cd0c461ba422585fb020e042c2a5802881db17440fb40dd81ba03b401445d18b5e27f221dc16b054e2b94284818b0122075a21ac7c70f921dcc3818768885f09e411741f783ee10bc50744338f1e17446a7442f885e17fc4fe442f932610ec217843508661854108895505ca430c50b89ed13fa14ac86688eb10e6232c276855b017e434a2e8c5110b3516662cc87dd0e261fba2cac1850312142221dc21313a110c60fb8a0e86ab01cc7cb425984920d520fbc9650862096436988950b2a27f40fb89990c1a2a3456080bf029220e42178435086610ea0fbc59503ee17443a888191756172a40cc43113251d46369863a886327f40fb85d10ea227742d8875104b207dc50588a913fa181c2178435103210c2454c59513fa07dc0a8815712d22e2c4d944318ea207dc2ca8259141617444ee8895085e10c445784a31c561af4501485182ae156a3a8c25910a2287430c89fd0c0e165421784350862)) (q (ReplayFast.packedGroup 6 0x1d2469b4367875210541c182dd05c60e5c37c877306d20d9c1d78bf50eb60f2c55081d70b3a4d345ce83e3187a2f1470992c88eb71c4c04e809102621e3428e43cb98d24e2c001922709ce3ce47a282671ce50e5e1cb83cb05c605740cf83ae87970e5c37e83a9082a1d6a1cbc9ff05aa0b8c14f815d04a6067c1e5439187220e5c5ed43cb8fde2b249d390a722c60f2c136825700e23b724ffc6fd0e8e1dac515841513fd28ae3ad86fc93ff300c9a6916c924f04f449349fda6f636424d4c1ad06ed235e2a388d71c891f160ec81d5013a171a2c3c5870f89260681f8980880724bc433892d10ee100c5304875848a4ada3fdc7fb10ea26a24d5c7491b2117d62fa921d233925fe4bf81b903523ab24bfcedb034e412a4b8c39d12fd253e1ce86bb22b524561cf82fb21b21b1c9a386a3086d238e1f3920286e30e7435d837091774a2c0ea48b78e0e1aec5d6483b885604da286c245147a14323a8d2af0ea20a2a1ffc41d25920ffc5e344f78c4e043441d41f781ce13340fb84f690771c8438444cf9c8a20ec2674851813a33ea291c77b1e4635f21fdcc090302315218bc00309ce4282164c6bf130105760ae8c6884430e843ba415d987a0fec042852319060b543e187ed0dfa4d6c0ae8e5f00c62e740868fe303f241f41108bf515ca0fc491580df01ae21ec38c82c9057e1192110c3ff071a08848b4888b111a072c90b885b10d647bc3f8879f062d148e1fd808519060ba439185cd07fe2f145fa919d242608821f2c10b00510e662a3885082bb0e646a383ff083a222c4489217100a448c38182050a460e641ae83e516c605745a44885802a076a1fdc3fb187921fe28b813484b31dfc12c487b825e4cca12cc38b0302391443d82588f63330c540867684ff09fc6a143fb810a21fc64382d507f61ec439185cd0ed64d343f783a922d90fee5e2872307f6211c1f985cd01ca17f463a8bf503de08840a4888d11961fbc1a489ff18f521fe643856d05d11ec61c48c188ef30244014477585f64a3a391c20516d91bfe31381be8d5b1dfc72285a311a624521a8c10b26d106fe20a9287037e1ab43ee427d871e19820b2c38f259103b60b2816d0051034e13e86f4810b2bf404283510abe2b4c2af80ed0c1a034c47e813f0c1a23f45768a2b0a6a1ae436680a901163bf2076c3df0c1a034c2b188fd146604fc72d8a8d017e14a40a48aff15ea25c407686b913fa1a541698ac28d2b1c1c36840d38abe2b4c57780d30abf28cc1018ab681a7183498c8aff0c1a2a3472d8a6f0c3e034c54680db112a29bc72d8b0100920fb430681df084610ac14b82d30abe0e0437f8a6f03be158456b869511664f1a37fcad115864f442c3c7071355157e30f8177138a05040f593c70bee1c8c355851a81a701241f681df0dfa325c9d480b3016a05dc4a180d313fa2bfa069c4230856310c1ec8325066e1d9c6e08c510cf61e4c06944ef8f761dec2a38e5d0f950d4604282e515fe2bbc04282df06a110d623492eb11f90d46277808515fa10d437e82d913fa157c4fe8abb156e2b0c1f380cd0c360d422afc60d151a23f41af813f0a4e45fc2208abf0c36238a277c435010a2bf416f8aff15de1bf44fe8b010fc6174c35d86cd23f110d604282df15de021421a8afd09de2bfc55b8af9157627f41f38617019a0d4416c8ac289df1bf454680bf0c1a4acc2ce83ed0f86296c57f8abb0fe227f4495892d006a216c96287970d762ce414787b10f6e2b2c119875f07063ada21ac08505be2bf40428aef07be2bfc55b8af916022aec4fe80cd07ce13d434e87e324d21864381877315862bd420390b710b2218c469930d03f242b21efca6f16010c2e7bb835f2309021656d8a65010a2bba077d3331f2e1b02042cafd14d203bc57e808505ba2b0a042ca630c1a4acc2ce90d509de2c0430f8abb010a2b2c52b891b07be042c18543df8b961d04873430b8e82253a042c61b07be1eec1fd838f13d60d74445888d15f2485c465843515ea04fc3b284410abe0524042830a89df1f7c3859027116a1c4c3ed9333082a4bac0858587252a496c61686ff0e9503be57e84ef01dd1c162df84ba8cab2e2423144ef94d62992252d3d10ef616a449692c50ca903b635c84410b6213bc45b88bb242e21fc3fb87f12246128c252855f0ef21dd4382805f0ec6221407645d391fa16fc2f085e30ba618ea511c6190b46151c5114a6b95b629a61a78a63840a2ada077cafd14c61f0c56d8205156e18340774a6394c62bfc56d8b011586081455b860d15760f7c1fe92b3084216743b986bb073229a43db4a6595b6083c5194a63855a0ba2530c38b049209644d481f919e513ce05f84f2935724bc433892d10ee26aa52fc6910a3d296e3bd8af8886b16fc21a4a5787e2246c0b3850925c121363dd85471099256e4ad82d0929f147c28e84d508da0de2084c1090e42253a52ac5bf1a81294e8be91c3092e3bf2526c5b123851bbe9a4868f0ddd29165558ad502ae2b12521c4c50d4a12f229bc53714ad136e53580c516fd110e26d8442947308d468a4a35873e0cc2511d031109d285e1ca8a6085030a0450b43b9879e0f0419c431587720c52510c70326650a3611a828c943b1b9c61f4a1b8dce14ac278890f1f4128661098ada942f104c95e4a15947203245824a1387224c42508c70302bb) (q (ReplayFast.packedGroup 6 0x1af41249110917b16bc54b488d8fce23ea442c2a702d62b9406b80df0a12269404881d490ff21f45068207041a1cd48618ab68ccb0cac0ac45438a86170c04e8665063635023bcc0970ef121f610988759872084c30a88750a6e081c1088b4307e21cd40b581ef24560a9c53e8c2f186e10ec2e685090b862e14048818b027e075429292ad074223a4602886308021c0c23992ea8037183c00d80e7243521d6103821310922d0a2dbc5b7184d215e9bd837c909304e4424466588d2199404e84bd0216041c1ac80ed06752126513874d1179209e38388a490233fcc316414b854e2b9421d80df0a12170c2288091027e1b34239814a885f1c1c21747ed820e146a3ecc09d13b2378a29bc4d3175114b629685368eb70bec1f8816b15ca165445d4751974e06fa38cc3a507d248ac0b593f901ae037c099928503aa1c6423e46e9813a0e942a186e90b8605b408388848e4748ac2f2816b03be0e941f4840d05f6257419846ed8b4e22522a1c5c311e9134e4ef84d3040e084458d8a5d218605ac9fc85cd177a2efc05f8b770b5e0b942a146999196288a2a1ca1b1791143607681dc89a7084c5d943ff835a23921e5c139019d0e9e324828487231f84175438d871640aa18bc5a7184109de5038bfe84e71dec4b942518efe29d2126c6130e0e1b9c54341f7941e1cc20cac7810f062bdc128415d86a621f481e414787da445209bc097039a051a065c0cb082d00863f3813680272fd400982e50042430c16f813708562e745b68235072631d49a68be2811f099c7c74013802630f202bc18525b1004e5fa838f0042015c1ee83fd083a222c90b8013190600845ce872301ce183c0ae8bc5046a023c3f68c8722461c0c266810d24e61474286817b00061cac876408f8042004c1fe83dd083a222c90b8723011e057630781df190646746438d3f099a006c31388270bf620b40fb890c81831bd41f28134811f13dc5e2405d821611da02bc20524222db2009cbf5187a0b8c98a801305ba00841c683ff111a216c5ce8bc5046a09e43a8860f0e45004e5fa8c3d071a0b8c98a82dd0042004c43a8b9d178a08d44f5888d111e216c9628ec3017e348402b874100ba10544e987dd18f61dcc7f08c7480af004c1718b9d046a0e3469d805680bb1d2416e802107520f2c09880c080af008417188750752429a009c38d05c64c5416e80210dc21cec3a386f30dda004c645841d111a216c5ce8a39178900b602b8ebf21d2099c8484021804200b416f8b9c805b00b40ca4021805a008414386fd26b6017416c808f17ea0a1c9ad86fd046a1f9c87a408f91ee2a1409b8a9b08561d6a03bd0f50856428202ec28726b61bf40ae87ed033e0e448b483a700ba43d411a8bf480bb2a8454d88f7205247e478d81a304ce41f41b29124805b0b8c03b8a9b0e9200b4172805d17ea4e2c853407785ca017403b813305c623dc0168bf52716429c79d8747062e31a202ecc3d071a2fd2016c2e3173a008417182e5005a0e0c5fa8c3d07fa4c5420e889110ae23dc0418235000609dc3f583af013a074c09f849b21c500b61c182dd05ca0b8c39280770d6a1d243a2873f15362fd461e83fd262a1074446889110b6215c1d48341075e067c5ce823500063b041398247005a121c24990c9279e42e2016c115046a43d476090f7212a134c02e86991182231c4248811049a023c0168ec280ef0b7417282e3004201dc54287eb0ed64d348ff90f904da3c7a03bc07705ca0b8c0108543048a4c4c3f587d8872f12541cb47d9803a1d2c3ec813e8a870b9401087eb064d134e08a82350006150c27384d28fb321fc25f407785ba0b8c39d90350fb24dec12b80770a391f661718a3d0e8e0c9a135c3bf255108f6008800d033903ee76c81b12005015e02b826104da3b3202bd11f04be3c42010c02105be0b6417286fd26b603ec02b88f7026608f402d880f0fb227fc12e8f55221609ac88949ffa6b61bf47a3800304d642c23ecd35b0dfa3d848a4913304d71394634423da4fa1e3202dc05b047a09ac12e911c847b4394132908e80b7456c85082612201015e01082df047a2a6c07d82e50dfa4d6c03182d90f7a1f0c08a93ef25261a9c9bd825519b6005c1a0813708521b349c384790c9219ec33e828506da00d402d87d904d23c5c77a80571d551f668b2913f00ae412202dd0a11d7a430481c90b10372016a11ec0fb00420b9416f935b0dfa0b6437c823f047a191c00682570eb71d6c3ec826504de3b2a3ecd11d04c63c3237cc6f90fb209a41358f0c8fb33b64136915a8df34284872826f1d7903ee01082e5107500860ca802102660b8c16e931301f60f2c3a4873f0f1a1e821e5cd910e261e3207dc3a9082a0f2c07d44d387c61f6207dc02105c60b74099812f0e2602fc1c18bf50752105498987bd09a61e3437c80fb102a4c1c1ed8b9d0fb308d461e8bc513d64dd476144958fb2125452947d9891e126c24e8ee4804300840cac19502b91d6e8ad8ed904ce4402244cefd1e8212247774397a7be3bea1b3c05108a506561058c3c805701f40ca4021872e0b8c1b3802b0e922a6c5fa8393214e008411a8b8e80570d9c1718725072e04545fa83930eb60914570823d00564d348b2914b0fb233b489a475b98d21d6c5ce478da6f6272c28e475b872608d418b8f3a86cf0ea420a83670797) (ReplayFast.packedGroup 6 0x430c63382892186052c292876b18ca0a24861814b0eca057460883a30b3313b46364525a1862faa275c28905ca081c5af8b670512052c18b876b02ba2cd41d18765029614942758b528a4b1d940a584ed872608d435d90a31536457a275c393046a4e0c85143878726148a18bc207164d0a261098b850426263410984c1029618a418b8387051202742e1876b1362262c8f987750fd6189438984691b5e483c26186c324910a261098615070e180418b84c1029618a409f85b70a4a18b4475886b10e6232c3ba8c3717ba0f8c22087650ed615642ed84ed09d60a248688c050b321fac3a089d28b33468412290f88a871804408438784261304617431d8eca0e4c35f898106390c5e10984c11d8e052c61783170f1a30e461b8bdd0c0218a43b285470ed6150c0ae8c05082a166430187730b4e0f8c04e8799017e16540ea838305ba1ed45d98917046a216c761415d8eca0e1c0ae45438c0218a43f58c411cd2477c2a193d08f33169c314813503e207bc08683bd07262ecc2918c41136e166422c87730f6a247443c478d829613041098c2f0c521dd637e87ef143a1dac4d8920882130424174475b821611b428d4317829613041098c2f0c02185409f83170a4a18b447588cb17ba30e461b87578eca4d821c2c27907090c561f1823521a10a2e18a828a8e03083c54a460382922022260c98f1d8e030626083c1105a058c9b580e70dea03042b4801a877747348be84e91ee10e1617a8385077515ce0c280288a6707e42b9452182f207849ed44d38c52280c2998a9086231c7454943058ef61dfc59b42fd8f3219da0a5c14b0bfe180417e8305062204e4106821114590c460a582fd0bfe180c1068aae860b083457442fd829617f49158f9e846328145aa421f847a4f3493880f8832b05b404d81dc82c30064390834d099a42aa0a5c20d0426087c56d8231043e0654109821114fa21f46028213186e48ac0a58161099e03f4389933282c30c1c0b088748297084c4248c2f042229f461b86150c521fbc61f814b0a56226461c4231843e3b1a112c2131685087e1068211060e087c29082d91465087e1f483070c520e9410f82d9044a158c118816b27f21d6c94287c5060a037c09982fd033a1c049d6807d24be12fc2e34231846209de1038b5e84630c1c10f82d9044a167c26981950822244c74583a5040e18545868b6f04b2204459a8b55046205b431381bf0f9a0936384878d020e0054472423185f60b641d283e9117623c45d3818918a20c4202dd37f24be016a10fd2290e9a0654745861504222a9445e8a91102229420cac21f0426083456d8231043e084c30a8307131e21f4126840b0eae134c112877b0f8e24b443b8c05032a060413b4757843e08c44c7824d10fe21f431487eb1092084c0a58c37180a065461c424d843e084c62042319d8e087e10f820d042208c451990c30e6908c6314816b27f208c417280df111908c618386290eae08942b1816b27f21d3491583a519e20934377895903aa08c42e3424d874a1dd210fc307049a148416c821e849b081c108824d05ca2922126c3070c521d5c11284d307d2081c3f38a4f118e081c5b0824d1659231e12c8b348eaf0e941f482db05b21d5c5db48c18fa2310a44cce4524a243320cac18103292046373852b10211f161d287c4910b30e40c08c049073043441c487fa45a48aa43ec3a10eb520e639093328eaf25bc3f5471f88da1b32182c91112ee0cea134c26913b63b72134c2692562429a134c269060a43b2127c2fb049e0a04076456da4b2328a0b0c62902c215b2140c1e305011c0638f82410ead1bbe572874d27524a940ce44db818e136a361c6c30a151a3e30787010701199e31184cd138116f69a486ef0d1e199c2de479186b2287a38cc487235d1ba603d937e8d330bec1f482c111c917263c885928a43089429085368b730de40f7454392561a644984521841a08444f7852105ca28ca290c9ef0422081c106852114662adc1f4891505be158c31490c30b9216e437e8abb15fe2bbc3738c4e8a4308342b181970ac616e431485c915a206043bf906f1846092482244f187d22792219c7bd0c4e1482112c22510fa084454f82df041a081c1088a9f15f21c645b3422590fa14dc2a1822505ca081c1088a4909b21cd41d283e902d620e426c87351d1608445548211049a29ca112ca0b0449100e4d3813e844b081c27886e909b21cd41d28885080e18541128b7116ba093460e818d065a23943b987c7126222644d3840d25ae10cc09f424d96261df42014225840e1854295824d161e0894583424d8a56081c2038615049a1b9c5b08ff321991ba626c8735074a22142088625110e4ae416f84d90dfa2cd45868a0511f513c610882071492136439a899b24562b942f180bf19e22a94295899b09b21c3c5288a970b5e13c4479890f13e1150e43e853710fe081c10885430dd223041728a3e90730bec0c688388dd3084410382e50e9a29222a1c211040e185446386e911822d4c5ab8a3f233a24c444c83a5169e43342a1896491830e944428a908dd30fa448686290fce293c3a682070dd2029c460490d8e9a48a2298c531027d231e1088207074a231c548888516a923ee12488e987164402463c411110e189410882070e9a292495c874d110e081c37488c1827e1b345b78b350a62)))) (q (q (ReplayFast.packedGroup 6 0x1dc61e8c2f186e278461388af0a5208421c8c9e105db4674383892f027e201429a8d86844b01dc61e415d80ee057430782ed07da48445608149044a081c5d18c87179631e407f83910fca293c2678c1e8723322418a8c78844b48441f68207044a0e4452742ed80ee057461e8c410bb24844176432f8caa118218ac5a30629089603b8a6f178a31d4109cc19041b03fc267415d80ee05741068e2b15a6321a106c077187a1974620415d860e05741068225152e084c63c422580ee0c1c37e82070426321c5d18bcb18de322454686e701fe2784678835f027e11047e1421380ee1bf4537935b18d22f145ce876b269a03fc0648f8319e23f7a106c2ed02bb01dc0ae8c3718f229bc63a415d841a084c112832f14de057460f432f80ee057460c4225860e0e8c1128a8d14de27843b58c5f18de0d7c3b28393088244d2112c077060e31a4641852f0ed64d345f2421380ee0fcc1838c3d187e30bc53689e10a5e309c1af821193621dac281420d94fa081e03b8aa914de2a8a03bc213040e0844197822509ae13ac1068a3305c201da197c4c1065e089652482250b590cbe26b84eb134613ac552861300ee14b4308899b200e2a4454b8a5d112a14ac2cf832e89af29f411284d689830844260862909822aa2314cc4109d62dca30ac4cd25e903760ef87170c46227408893bd0c1e133436e89bd08e217ec06e85490cc914de1a684db88421c8426d452da42201da219d27312aa10ca260c20d0a5a084c2608225131914b650c84c18a5a14dc27b84c08a6f083429b461185a601da29bc52d05a601dc84c452d841a14dc275852d213114de2d6852d8c2a38ac112899b112a1844314921117ee193c29b852d177e167c3168bc911da1d944ce464f9c5608449088bf7044a266c44a8611154a1bb454b8a9104b214ac539862d0e4623b453388cd133918a611292288c2b185403b84eb2131185603b85ac89d7430c26044db89d6193a182c30512d109de26d827683e34c4c55081f0870b0f8c1c24603948a053c4f945ff8ef61dfc603414f829e054c59e405d8d5e01722dec441027d16de5be8235179916be0c290d68b5b081c1068ab68983089439a44a398ee055c5fc4225840e01dc171807705be08921f2c0d307c908962608225042630fc30a807712da039442383f303de058c2f185df185e01dc069802902161fe409f852b186e4ab42d684410d7a23bc4408805094642ec39945a78d9a461a21ec5a30879093e1d0824e89b7045426d42738f8609ca2ccc3e9122913aea0e84ea846308c45994161801a05822a1c617237d12562ce84948a6300f44ae416587ba059206cc5cd10f9034e06c80d28173188c05c45258c4e26e2275c3cf1151134e3739152880715a49108028862f1c6c01a42898b7a04fa0a5c6c7098901de03b8b9700ee0c5c14482e5029601dc18bc21114a1052e03b8ba1062e052c30a80770b5e0a248618765133e2e420a5c07702962dea18bc20700ee2c320fbc3930cb101de108807703ee2a5a164c23517d907de108814b051201dc18b81f709a6170c1648a6707da1dac45e88cd23e61f8455489970805134e1088289059201dc44a814b07da1dac53388cd02ba100e539823507260e8c88a90a2862f084418b431d82c61ff218bc0770296233455288bd14ce1dac14482c9062e1bf43878a910a56475a18bc3ed0c1e07cc0a48818862b1d9440c41f7842204fc03b85af05120b240a58a670c2a0c5426985ff0c5a07dc476431587da183c18e81f28593084403b911884ef285459542318422081c52341ad847a075203bc28905ca06b4164827702960a2411881470706430c0d686fd0b5e2fb411a80770dce3192118c1ad04620b262d78c76846306b42ce8289062a027413b82d92186052c37e8231062e051c2d38c7113aa0b246324317835a16741448315013a076c13b83ed05b2052c31487e7149e051c55687a0862b333c0d642c98dce4fba13bc1ad040e26fa118c5af035907de96282c8835b0a240d68e2b02960a2427581ad062e1dac11890c317ee051c30a82770eca07dc2e1823521bd09de5fb8c77102231920fbc28902961d9413b8315074606344e9878f0b321c0c1be81f724fa31740ea831d82920c7218acc1d1022304213bc76504ee100c18a88ea84ef14946364231835a13ac144814b04620e8c0c689d30f1e0df447f927d0bb508c614484eb035a052c3b583170a62170c2a186fd04621d9413b4231846247aa2a1c4eb051206b40a583170fb214c67cf853111d6150c1038b348a8709dc3b283148a63185431682070a622dba18ac86b06290c5e7158615062e430c2a141ad85120b940d642c987260b220d6c4eb0512052c31481ad21860fb416c87e7149e051c30a85b70c521f9c301809d0b8635843b746038c521f9c3668235104243b22dbc14b0a872fe42a18bea835b13ac144814b0c521f9c0d685b68463081c11841ad874606342068a4f077e0b641bb81ad0122176e3cd81d48b6f052c18b820716e62d7c4cc8b3483ef1b9c29581f68a4b0c5481f93ec89d70a241728289029614942db876b028e13ac2ed4601846a43c22edcc7f18ee1d940ae8393046a30741d190a289d718542a184ea8b6f13ac0a586150a862fe2292c4eb09b21bf40a58317040e28145af8b6f0a561dac3b291d689d70a24172828909d6) (ReplayFast.packedGroup 6 0x3f3c22c853289df01dc9598c3c89d701dc61e860b06b210fc3068b43185e11e4227845106be1d74323800d008e137c5c280cd1ef239f424f84ea89bf0b5412b8d64864719e419144cba2f613ac3ea81e7202d1326306841784022d0a0aac8d9186e055456d817f0a85055603b8c37187a236404e85c50a8630dc20586170ac605f444281db07420e0c4d8877b09bd017603b8c3d00ba31043bd8619186e151c2d18417185e055404e85c513c22d0c3f8892b125a232c92786771c8a15d45ee8c0502fa0e840ed441780ee30f461b85a30a8e0174620877b0c32182c86e80c116861fc4495892d1196493c33b8e450aea15c45ee8c0502fa11641d088e70c86042c083873901da28dc0ac4155984e30dc2d1805d18821dec30287f1125624b490b88cb249e1d5c7228bdd180a0e8427d414d80ee18142d185470ef6273461e860d25d62d0c38187cb09de24ac26484cb1196156c2ac8155029a1d843b1841680bb01dc2b18c3d0e16409c3ef85c50e261f6c999805d25d513ee30284410a8e13ec11982e300ee30f47f28b4310b22e1494d80cd05ba3b0c5d944fb8ab63e4c2ac44eba2f60d7c7b742758f7e1f0413a4277822a09da26dc07308ed1256289883e887b183448d4353844a057621e815d04fb0814117c07716d90576102815d06a612541fe827d111e4b141178b5e86a7136c102849516de1f7c813870b127616742fe866916be2d343ab88c910de0d4c49a8b3489b7125410286d516e5057621e820502b9129607488aa82bb129424a83fd02ba2d7a252c20516de0b8c586401380ee004a24ac205164d01663058058887b08145b343f3821a28821eec021027d0a0e3e682830a150e5e1cb89e9103a457c3d391fc872f1d7c44f881d23ce1eb48b0438f920e256a18ac07717390bc603b8c5a80430e5c24a802114a6124c8c34021893e4e8200bc12b112a482c00b827b05c201dc010401780ee0f74178827b12ae484409588950f7a1044170878f062a20ec1f981df132a264400b8992862b01dc170876b269a0c52178c07704f604ac44a876b269a0f741788163087a25e492585e126360e3a21ec3dd02563d2444a43dd80ee09ec3b5934d025622542e1838f85c20e3a0c1c18b039e01cc0f985e103050e3e4ab921106290c7683981f91fb10c5603b845101aa1b348e89195027e11ec24991b924fe3c42184cf11237249948e842f192da0fcc0f981ef135a0ca213dc2b10c1a04ac7c88894825709ec7f282f102560fc43a683a505a6088416d840f12261f9c0b593f9251e158c0ef86ef03aa4cb426d42f184f63f94158427b82560c74178827b07da103c72d816302d218342b181df13c2187c03484cd069a1c242fd82bf09f6118a13dc12b063a0bc472d8169151a0b6c13d860d061207c495286fd00d60c544f08f890d9a028c21586f8862b171491a81d10d9a1be2184c12b05a60bc613d8bdd041e299a164cc270b4230da145cc3f170a1b9c617427b84f604ac18e8e5b029229bc54682db05a602fc18493d11256216c43582f1172e0f8c164839305150bc6205877b0c321d941784309991231e418a8ba284f70e3c13d812b063a210c30c820f06110e3e095831d04f6210c6208619081631043bd8c3713620bc62d1839321d50b3686e86fc84f70b3413d861905e21c0421e820f154d0bc6166827b05e20b341fe815d871e0f743b285a302ba1072178c20f0daa2a62166cc3f186e09ec18e87650b461fa4620876b23e6129444d427b85e20c74095856303be0fcc166896d04f6006429b44df8b4643aa18ec42f056204ac16d831d00ee1f9c9a9431d89be04ac158856303be13ac307831d158113ae03b83ed222a2e7437e935b269a1dac30044df82560b4c15844d780ee2e74641934d0ed613b21c8c0772711084e03b8aa2825704ac1098fe517520836095821309be135c1c88fe517ae08345f6439194de0fb47f28a4f17f61f941c88bf889bf135c1098fe50256083c5ee44d784263f940958a668427084c260c0771789084e2608077070e084c55144c182560ac42178723044110be03b8bf4856301dc1588224870f01dc63a425180ee30ca108c77b04a1059603b8c12825704ac107821102ca04ac30c865d06132aa421e8a96842301dc158812a82cb0594095820f14b905960b2820f025505960958165111e4b145528307119a084454b42b1841e2a8a117c7650423168c4b3415d933a223a095c077042204ac0ae8ad3178905760ae821102562b4c03b8c75060e4d342d1838682570844095860f24222b040a4822f17922efc18a8b76845f08440ae812b249a02fc908822f01fe0574204821102560c2490887bb27a224ac496892f126221dc433883d06a607fc0be8391183a2e8420683a305624d72117c6170f860c1c54b8aa514a2278c1f1892b119a168c117430980ee04ac908815d0c2e2a8c6418bc5173a03fc21742b58ea6118a117c0230612148a095c21102ba04ac72d8149045e2efc4018bbc845f0ad40ae812b045e0e4463b42b582ba08440958e5b02922a5c4018a90825701dc0ae86170f7631a45518c83178a31d430287070a5e102c07f854722461a547a1892b125e20cc411886709be04ac13382b4845f168c3b283868423057430b821126d648441128b85176609e453e80ff045e1c0c26689e10c3e25d2108c30714fa)) (q (ReplayFast.packedGroup 6 0x64e03b81928a6f01dc33140d580ee035215bc077056d14ce03b934c8a5b01dc9ad452b80ee1c52291c0772695143603b8ab88a1701dc641450380ee31a227dc0770a8113ce03b8c0e89df01dc60c44eb80ee318226fc07715e5133e03b8c7a899701dc5bc44c980ee2fa2263c0771599117603b8afa88b701dc57e444380ee2e3a219c0771735108603b8b94882f01dc584440380ee2d421f9c07716490d1e03b8b5a859301dc29c428b80ee2daa10dc07718e507de03b8c6a832b01dc643416f80ee2e7a0aac077142602120a6c5c503b502c6058812d2649027e105801a80bb006c53e820904062b6c13d8b42803701dc61e809f184e054c02e8c390b822b6c100801b168501760a68c3f00ba05520a6c0770ac6027c61e872502aa05bc0a681f705f60e8410d90dd0fd2065420a880b1f3a0dda10dc09f184e1ae461b872502a630bc92a8527088245bc8be880b26461a94362867f0c7e19d20fbcc37180a18642b188850a05053603b8c3d186e027c613801b1686181c30f85470c3211640a681f7032a301472284cf11aa03f4360851d0a361dc498c84c7185e1f3441985271c39053603b809f184e117422d8459187a187c61b87250c3231043f4840b0c5618e461784410299065603b815502de0e8417d8c3d0c3e027c61381530d7230dc20a81950f0e0b243e6853f0c56086c61792552106149c22081c505150b2603b83a1187a187c04f8c270d7230dc321851d241e30bc92a810702160d1c293844101da0a2e92f917c843701dc61e861f02a6027c613862b0c7249a461792550d82086c293834b090107de3b9877f180a065603b815502de0e8461e861f084206fa0b7c153013e309c00d8b43186e2f744d886771196245c2ce81f682ab2b6c20b809f0036309a0a9c077013e309c00d8b43187a187c0a98c390c6a05542968c3e82ab01dc0a98c39013e309c61e860b185e30dc1648527088213ac8bd415380ee30f431d8077013e309c61e861d212e30bc61b863502a616c427587470e8221ec29d415380ee30f430e809f184e425c6178c370882142c5a18c3f0a4e16c426541098b7e187484b409f80ee30f404f853711f9027e0aa8adb082e01dc0a9814902aa2b6c61c8195187a30dc1f98c2f0c0a05fc2a3859d0a560454306834f02120a2c37e843f0636156c4678883013e0fc452b92e10a4613ca04fc9b1013e41e20a9c07702aa2b6c61e8c3707e614ac08a8201168605bc1a78109087a0a2c37e92e717ba26c40a9902487e7055456d83f302aa2b6c20b8077187a110c305815503be039c09c843287e720b420b419580ee055456d8c3d099213ba0aac077187a171427781550a6e30e20aac52b07e60ba403b852b187a171404e84ef0c1605546208c370b4630bc0ca852307e62ecc20185df04b2301420a84fb0ff214ec1ac84df139636cc6b244dfa7b2137a27dc5e70bca25ec18c44038dfa094c14f93a709bd065603b8c3d0a5630fc2e284ef0bfa182c617860d168630dc2d18563013a13ec0ca840301a6143471682a91c6e26c429987770f2200440068e49137514ce25e8dd508da155c0768d288a1b139c39684e319ba389c6ea804d0cfa4b92201c28b0dfa38b20cac077187a14ac61f85c509de17f43058c2f0c1a2d0c61b85470c320fcc5d9809d11ae17744278c050fee218433b88e317ba2e141d080d303b606540c2840289f701dc2d186190a8e30f470588d70bba30143fb924f0cee13ec5ee810702160e8428643f380ee30f42e284ef02aa20e4620415580ee30f42e2852b187e13bc0aa8931233a448c1f98bb28a5714cc29b8c390a562d0c296c05d0a5914de03b85e1187a10942e985bf0d624c6c07e8c4102fa1dcc544453380ee14ac5a18c3d12c214b61008ada8a5701dc61e860d0cba23f4221cc41088630e200dc077186e30f41a78b8502de183423c801b185e1144220852d187e1c2c95990d50a563e4456d923f0e82439c35f808d014a3b9200dc47902de006a296c7250a4e1b9c37e917e8a5730e43f4805d0b95142e03b89331879042603b8c3d0c1a042427744438816055449890a4821301dc61e8a7d0c1a23f461c85c515b6042403b8c370c3230f421e882d17ba26c43b58c2f02a6406c6998443201d042603b8c3d14fa183447e8c39186e151c2e28adb02fe18642858989027230bc3028523021220cc29588d50c42150c620410980ee30f41a787bb18821974084452b80ee30f43068139185e148c61b860507e2171447e8c390a8e2b6c0bf8619069e077c41988d71256235460293d1215a31043b9865d082a36843ee82bf05d1148e03b8c3d098e187c3ad450b80ee30e456d817f187a29f43068a572606148c5ee44438c0a110a0b7c077187a18340078011001a05bc61c850b14fa14241c0892517ba05a456d855102fe148e4d8876b072a0ebc826450b82de30e408a812b04122b6a0b7c077187a183430e863500ee30f4285816f0879142e03b8c3d186e16fc61385c115b62f744d8876b02a6142c2918077187a1834295892501be082453e452b984e01440218049034e3ba42209273185d148e7f6906700a2010c82b84931d5d142e03b8c3d0b822b6c61b8bdd02a61dac4d885bf184e18340ef85890afe01a430a8c2f115e110480791772302010c2438ee88a071dfc2d190ad123a0e3227dc619088e) (q (ReplayFast.packedGroup 6 0xf4e2e2894511c218c440a83ef11561494321829911810dee470937b00f2205423b851509fa194c322401d803a0db644d8052803b014c86e80530b8a0b7c171830d003a1b342e0834f128a1dac1c78816803b1714366801c869312041a4849308f63bca1a4cee5090e45ca19ad20523f61cb48ee42a3854626ba186c053026204cc04e830d012e0b8c16f83350d9a1fa431d85c103a6073c0e4836d08a20ee43c4837b07de0d221bdc76b071e0dea1dcc5e324c10e3e0ae89b086f7477c8ff81af23410db6305862b1a4217ac817436b8bc635aa194c3291f210cd616f801b05be014c1718335206607240e781d31f220c340ae83ef01a60d2604b80910ef211f42ad4335813a04c40298335012e024431886c11232034c3e68f97134a0ca219ac621013a024431d86390b8203ba127c5c11682093c5b242bb8c8e48c2145c201010909ce1058084849f09cc127820504162ad2127c19f040a093a140c5c511bd09ce0f2820b049f142c30c841b15fe2dbc7f2834f17f231dc3b5824f0b8a317413980c118d909ce3b285a30a8e136430284410dfa22bc3ab8de5233646042ae88c8849f183481941399fca04e404242318c4218da0bbc54b02ed05863f1834882af09cc2ff8c3a815f05fc9e88af70a85016e260828b00b60b6c10d82d309ae10ba02dc20905b60b64169816108ba016c296874d0461016e16d815704360adc214820908ba093c16c82d304621d3457280af02d64a3c628875510524a9402d424f9462093a0b0c35105b60adc10484290436055c16c82d314620a0435d8161071613ba0b0c19302c21d34057816b251e14b437e875524be456a0b0c08509be131c34786ad02c22252148c12100050a0616d859905010a3e1018417046a0fca140c28106620bec0ef83790d320b040378d9085170cd4260424f849e0cc210dc2d905b6086a119c3e7100e0a420abc2db05b2055c10dc42b02df0adc109415785b60b4c0b7931315362a8447b8335056e10a488a828f08660a2c5fc80c50466055c10d428f95c22a6c14784cb14ee1082147c8f715422a6c989842f045e03141c3815704673ccc797826f1ce1088615d836a82df0b6410982db05b20b4c1b688530c8e1a241a88233081e0a3c21982090a1a05ac110874d077214b48ab92a508864dfc29782d10e061cc4482921722461c840b7428f817e103c285820908b605ac110874d077214b48ab92a50a060a3c9bf852f10b60e3a1b6c35115ca49341a9c20901090d46101822e868f080c201433585b2084a18fc4cd0c3e239c199851e8633182c4c388aa858b27ec0628b1484ff4efc7cb88e684e3323c4b580790c8509a61018b1484a3191c8b342398c1642d20e1c71d018a2d5a0dccba319121b9c63741b7961628145a9418f87a600f419a4187898a0f720b2c04300824fe2093ce81024e3bfa07dc0fb037206cc7514081a42218f203bc2fb025605ac1f8928f15ca48ac44a818f174e17842ef818d12f2166c03981d480a70b8c16f80d30a82014c03b801302ca1fbc1f782d50102061c07681d503ba06dc0e183591aa242320e1c4bf26f612320dbc0ed07de12cc92f80e10d8e11f46288338830f0b8c16f805300ee004c0b287ef07de0b54085846d0ff21474138829d052e09a43d087d71aba0b141b686fe82cb0b8c16f87ef02c903860708af082cb0b54171807700a6150436680d522c604fc283826926f6280203bc541013a024406982df061a02041a9837b07de014c04b847d066a019c19c90370b8e314423b86cb05e206dc41080770ab245f424191728103034c1fd80530102076c16f801305c61fbc2cf408180a6150406989a501c2004c171816d19ee08e4154871080a70b8c029407788820d1c102825080a7004c16a83a11aba0b7c00980770396074c3f781870aea0c9c2568053026a2acc0408bc30631014e16f80130fde01dc0e981870aea014c1d08327096607442a080d3021604bc0b28af108f9061e2a082d505be004c1d0807703a2014c0e581d30fde0a7c14e823904760c7c09a83e503c22f0c1a885310bc217a42f8854d0b8e115c20c853f097e09fc1b985d480ef0b7c00987ef0742173416a80530a82034c03b81c703862ab411e8187021604bc1f2847d03c20d44193829f0afa16b41339117224a11347ac45ad9d0a3c142268f1a8afb47548fc8f81089b139c0db43518fde35ec0b28531047610645388a0882cb35ec1f7833d089a2534363825305560f242be816521f644a412f8f20830f0b7c3f7801307de034c09a829d0aea0c9c2d0867d0cf612f419e807d08f901de00980d300ee042c098818680ef0b7c3f78077013a1b3406a818ba0ee07e47ee407780260e8416f87ef00a6034c03b83510b4219f40c584bc8b431b1c5388de8889b0fbc6ce435180ee130c0c5c46d030f03b40eb40778d9a03548ea91e920ee3c5424e807680a7034c1a889a5030e062c18c81cb038e0634311854100260b8c16a82df04722bc405387ef0aea11a422689c313a2483c37b86c718a2014a2bac6cd064d0d46069857500260b8c16a82df0742029c3f7859f03ae0d44076459f8a82170c4a286cd003a04fa2bac0d307f70fec3bc448f891e04fa09bc1c7026d156e9658bc28ab3470c8d79317230d1506060853985be09f613e822487f70a9c009407780ee0fea042c0770109) (ReplayFast.packedGroup 6 0x2e9c17f92e921550ade15b805304250ade17082b685ab0fa451a41a98fca24ea053c35717f1027e277809f08b606a4285838b07220b541d28e8b05b60654295877d05c20bc46118aad014e413c0c084ce85e313bc2608115074a0e2c07f82031f4e08bc7fe874d25e62b9216ac50b0352027c22d811505aa005c1a842d589de10bc17881950efa101416a82f5062a0f8c1ee84c104f21fea1eec2db07210bc671583908353027c285845b09de084c0d4822505e21fac1ee827d07f217349158ae5062a177c2f180d701be0e1c842888b11a6391426782a700521c4c239851885e306a4109809f08b6142c1ee82dd044a130413e85cd062a0e1c57280df01ae48ac2ef874d0a0613bc295838907c209642d584cf087626942e182f117ce110482181f928223ea21f0c225032a186c3be89ed1a790f7600982128353084c172850a817702ec1ec409f833e06a4481809f0353142c10482e5042505ee9a2805a82ab0e840094077874201da09bc091026d054e0a9817b02aa06a477843d38eca2d7a1ddc1a71d450eb6325865a86f70a4c56f437984022dba1abc76518ed0d3e100822e8693182c26684e086231ce437e41c3822a09ea092c28703860c4201cc03909ca124c09287f2866b06c40d38fee861b3a940d08eb0829f180c0a78b1c85bf1dac16f88cd22950b7e3b582df22950b8e19a87270e521cac8fc42df843a26c2064d2eb2631031e06380c916190b563dd81948477111405587dc83df456c8a384e71ebd06f63638a430d9906ae83b8f150346408a047c08f1d1a3eac12f8f9a811f023c74482611d0d023e136808e835305ec2428f068337000c2a7936f1d8905ee0a981550936120c7794155893e127438c415389123d04250848b2349052e0a581bd035241b20a5d1550356412a074c3af1426160a070c17b1ac9034647e93c4819f12cc3664005800a033c06880e1010a03a430584fc81c3034418682df000a0ebc067861f069e08ec0a582e305aa066c07081330262271c0aa86c10a3a054c31c93010f9a4aac1be40e183360c34067834f05be00140ba8a1301a2191c1d782d50b06336c6c8829d0d1649d4070419b819e0b7c002814b05c61b34259845f01c1034616f80cf0c3e08ec0a582e301a21b343639343095a194c32892eb06de1fa431c40d1861a0b7c00280cf069e08ec0a582e305aa066c06881ef045312fc11441ef85be001418680cf01a2117c04282d505c6052c11d834f03364dec50983af02ea160c6c885890aa2090a068c2df05aa0b8c002814b0476033c1a7830d03360ebc0f790dd094a03443f486f126f6395c1b741ef875e02142278a130b7e05d422b85510b05034632188e7015603441ab419b875e04cc09889c702aa239c0a98047096a114a0aac4af010e01cc1be80a50b1215420a9d275010a284c1d78115033605548a390ff227a44c47af847902a5066e042827303dd05560428a13075e44c41d7813f02aa066c23d913c845304fc0f6c349090208a40f6436d88e611b42e5430d800a0b7c07082df019e0fbc11d814b05c603a486e88ab0fd20a6435b8da083df1aec18640e59d323a742488ea0819f004c00282df01ca033a0a9c4e50a4503966df83ef01ca07bc0b383e502a50d5609886c106aa4cca11dc005047609cc16f801a861b08045a04297a4de1bda140c4e709c63d3c79e825d1eb508ee16a8d5d01d2052c00282df0476437493a88ab075a1a0c14f82810cda3642140c4b3247d08ee90885388377082c11d4153837604d20a5c14b02a508ee1008b3a82a70b7c0a9414b82964bbc00282728297001416f814b026604c400980cf03770fbc069884703de0de403986c0836b4dec47f92ea804304fc36680208297001416f814b00260d3c977808502ea0ebc3e7417b836a06ec74a8ea104c23a4a0a5c3ef01a6001416f814b047605ec09a423b800a0b7c07280ce82f7042c0bd8379019d05ee0f780ce82974bbc16f800501c3027c042405993a24baa002c00500a64acc029860b050208ec1f78059000a0c3417180d3052e05ec25e8a4301c211b40a5928d08fa03b419e417b8cfa05ec9a192ea852f1314261835908da03b40ee81d7074208f423e92e706790a0616f82e3000a01640298263069e05740a942638ba60a0211dc05300b20b8c16f85d31215052e1ac823b02950166002830d05c60b7c02c805325de31b41318c25186a110436686bf0b62461c47084510faa113c6b2800d13760774323929884c70b8c02c8053069e093e1028b6e80b3014c00282df02a6001409f834f05c608149778b5516be149c35e86cd149900761319108800b0b7c00d82df05c6014c1a78005040a093a002c36d0d72014c16f834f0b8205741f782e30b8a0db400e87e900d218c431786cd061a0b541bd834926f601640028297053a0a9440a88ad07a619041dd43d380d21f441ec851112850eee2e0859d07a60eec1ee875f24f21ee43ee891f07ee224c20e83e113f211045af43dd8d1a141443443bb98a21abc6748868800b0d241838287026a145c03c847701a6314412980ed07a6001477e8f0d0e523c3a002c49323a240647b883bb0aae00121e9d17d23261ca48c8405981d2228402c81350be214521bdc2e300a6171416f801d0fd20d3c2e0815d00d218c431786cd061a0b544a280e9026a0dec1e980ab1e59))))) (q (q (q (ReplayFast.packedGroup 6 0x14b4285824d070e0ff428184ef07121984445889111a6201472286bb1f42133c3978a11112d09360028314832b001402d82e50a16093418a84ef0bea0652190c859242e46740ca424d800a06fc16c82e50a5a1bf420884ef0a56189c95c9125085623a20dfc3870026001418a834f0e9a08bc1f383cb05b20fa402d82e5074a09e428581bf09de14ac2fa81950822096435d838b099e19343128d8321fe0c846db82f321b106fe1f48a4f0fce0fa452782fb074a189c0df8ba70f9a05b412643cb80260d3c3a6827c869f004c22d83cb21860d3a1dfd37b163e27d411441ff9192234441b883503fe4f240f4439987d6293a06ac6090b7a0e6204bc1d301aa025c215863a8623418c0fc8fd086074e745524291812e03540e98ab084b7078c0f0856883db206c95941e78fbe24ea0e6c4252565071e30e84ab1f32164a0c5c20303d9039e10780e6826f07b41078b3c812f04dc04b805d80ba080c1028a7c80bb2924107805c81df20842ac40d39362083c466409783ce04dc06a81c703a6073404e809101de025c7cc818b0ef2034c1c781050ed60896112825b230234348e3425b868a4c5c8c54225a36645dc24791a884370c4c1a091808333187c3f640d39f2e089204bc0ef01aa071c04b83a90f1e0ca204bc1e7013a03540e6809708a203bc0e381d31f2218ec7cc818b0ed60ea43f4877906060b7408380d3266623dc0cc835b06221a32077c0d5038e074c10d80ef054e1de431d83290f9a08960838918843703540e980ef054e1de4959863b020e096c46f40ef8122027406a81c703a64acc7cc8bc30ef2041c07741e781aa074c977418b9786435c1d4413781aa09ec0e6860d03e60efc49281d301ae3e6409b415588d21d3a06ac0d5074605541584165875a23e20aac15501ab059410980d5074a004a06ac165042602740f3810d038e0b7406a86cd0fde062a0f3c09f04a905960b28115082e08920b2c115074a014c47b843302ca13bc0e6821b00b627d41248ff105223ce40f3822e85230454020930b05223e3a0b2c3a500a607340ef83ed27f20594560812b055e17842ef85e5112a4ea407a83cd271e02cc20f83d888670e9402984ef039a086c02d89f5049210cc9fc82af0ed614cc99680ff1f5d10ce1d28053051d027e392809e882f105c20d84218386084a20bc41b0f65101623c84fa880711e4968413f892e04fa045c08b027d0ffe294813e87e316ec09f43df8a6a04fa1e3c5a9027d0d9e245813e868b120c09f434188fe04fa19ac49b027d049638e81248003121400040db873e036a186c33506190ca62e08328851b0f8c146414f829e2912191c4b30eb901de06c807685df0fc42dc419f833e284a176c1c5124d0ba639b8322841b0ab410642cf803629f20c7c3c5031d0b1618384ec84ef185c42642718fbe0b3a021c60d124a010c45c42698cfa0d9a12ac2e9000a0bba11bc5b3027d047611b8fd1023a3bf211bc1291c3507b6520820514f10606525820514fd05de1018b4081cf080c59d40d18df20d64262402583da1c9401283df06822a3404280e70c1a29bc0ef92ef0b3a034447e8895032e1e5c3c1892d249e1e0430d81811aa615141a440d1899a4bbc9088a8d01ce396c024860d07da29bc0ef8069069205042e5896b0b4a09c408892472602034485a402587be07b40428a8d01ce396c024860d03be4bbc266802500d205dc51285cb05da16943338abc804b2a3404280e70c1a23f444a92ef0b3a0f7c0f6921115ea1dec30b861f010a151c55d93d1125a24bc92788670ae211643b8864301fa00941658ac283db2b4c57f4193822a05ac7f280f7074a1f941f482db1276293c09f819303da09a42948f5d0716080c58841ed858a031c5ba419382d60fa41d287e5085a0f1c52782db1fca045412a81ed01fe064a0f6c7e512760fa41d2842d078e08dc09f82db10aa2ac42e082bb27ba3fec0f64193822a03dc79582770492064a12ac2bb04a9064e1c58fa682d704541a88ae502d6246c1c883ff00b60ab4678819304b71d049994193822a0d4403b839107fe0e94201805b09de2b941568cf102d6246c2ef92a50dfa14b40c980ff04b63eb47da812b112a01dc0b5891b0bc60d1401a878525d223ca201c35107e22b940b58391074a4de21ffc3a507e24df21fdd2e501a104960928b9287f31a9408dc49508ed045e08b811b1c4a3c921cdc39b142d0fde96f820b07e7080451d43e583ba1f3c04240a58022006405241bd837a061a1f0c6b30d4e08a215ac515092a0ad21eec6cd04510b262ab8b2281cb04fc07288c50f150186341866c80030b2429b88c3000201820a7c19f029d0a761088a9e84eb1bcc195827526c5046e08f811b1ced08de48893d6811b023409f41538986054c09f40f18af2175c2bb404b807a012c14e80f103c602cc2b0417780d24bbc2e5861d081a0fb411b8e5b0c1e077c2668349137a16940bb896b073e2b5a13fc31902b209fc8704357a1ba021217fc35723fe0bfc906435786ae1e743d491f486af48043cf91e885ff1e8c8f942f594b2080c58b40e581ca0bd4805849f20190bd624c849320310bc61028a48856f0e4c21741838406084a06dc2fb081a0ffa029c0db00a60d4410940db80a6255c15b83eb002e04ac0b58ae524561c8c1d2889501b6178c15389a5005225640ea818300da) (ReplayFast.packedGroup 6 0x31dc00a80bf085631b416c8133003a0d7c02685c508ae4c0448c401d803a171448c87d7030d007636685bd104208a48988ee526f6007206ac1350ff204143668102802b0b9400980d101c6054405f842b191209e463682d901fa042c0838131025e2a345b780cd0c120f9c100808503fe035495983e503b606d40a480150466013c0288281120103562ce85c50b821b344108c7f18da31dc2de80d51ed249545fc40bf802618ec06882e501c605446448409000a1bf463690d526322dbc2fe80cd051631dc63685c50b821b342de882118fe0c2c05f91f882a31f8c63684f514de2b8c3818b6f0bfa03341f3815103d220bc418886310be10047618c1d046a13c45fc415198ee29bc5b784a302a22e2c04240e38026182c13b893705ca0b6400290dd12c2133421586cd041a057c090930101c509de1728aff21860b941bc424b845208ae355851708ee064e9e6813482134ccc98c40d185ca0b645e4801303261f8c21582e505b200145bb8bcb08162efc11580d115860e741b885b5178204242df86fd09a62ef2115c2d90026064c35d87e308560b9400286cd0456225c5de860b041a133498092470242038e0718adc8457004c16c87e3179600145bb842b05ca1b44381820d0dfa2ef437391cc81a3004c16c800516ee171404e80d10dce4bbc5de40d180260b640c986bb0fc62f2c0028b7708560b94452870312664bbc95992ed16361bf45de887b08d60344066928d1539089e17292ef0c86204c106c01305b2001487081310c8613349bd809f1b21064e0c982e500260b64002820d16ee089c5e5893714de2ef458d80cd04562f041008ac317162ea43d88bbe845717041008ac2844f2f2435d8227178218742df862b0d9a2ef437391f8844f102c5e486bb0b3a1dec1b893d1158624b42e292c50d9a0e343db91f9175e0e4c37390dd09e22e92106c2e50026001416641938c76004a090d24702b103fe1728089042603fc0d48121010a2b4c093c2011491048607f82e50112084c30f8ad30fca0b8416d856b099a048439d864308c2129c93a41218c160c6485a84a711cd03fe172808904261f9486e82e50112084c56982e101ee03fc3a2812703262a44042808d015204841068ee109ce3b9a106c4e509d23bfa090c085011a02a40908e7b09c639e20c9c75d01fd049e39f82e50112084c3f293190c76032499985c10d2104860548085011a3a0207fc2e50112084c3f280ff0e960b8409080a905b64c64064933326f63ff4514832682430b9404482130fca0b8498c863b01924ccc81a85c11ff503fe17082e50112084c56980f714922a4452880cd01fe2a5c0828103904216f47b440ff85ca0224109873b15220b845288ad31492033407b88211ee239fc7be84e3254249940468f691ef23db407f8084817f137413b40b99dfa139c73f409f92222b7400588708113027c4008088813f022404f80b9085e1d341a840b985c2022418a805b060e08d41f180b91d8621744368351055e0adc299903a817302fc062924d045d027e104845a811308341708103013e031c17280f705b6022405c8911032639e473d812109c639bc0938ffd1451064e17080b9041a23dc115822705c2064a113c7e505ca4e6c039828e8173083404480b905c2040c04f80c705ca03dc739822704571f9416d82e511ba24ec42a422781720b8404f82e501ee248c001420d813e0d4207fc5c1129502e61708103013e031c17280f70172022407f820d02060b9416d82e1013e03dc06380b90fca022407f82270456092c46e82b3095e18ea159c7e5051f0ee4484424b8c3e39fc1308e7507724dec99d422b8fca0b6c172822b1cfe098473a937b019108ae46e851d095e1402113c0890fca0b84081809f018e0b9407b8745041a08ac73d8e8109c639e4259863a81ff03fc05c80890fca0b84081809f018e0b9407b82db12760ffc113863b1cf6073c191819305ea1dac4c14227820602e43f2893b013e0b8406382e501ee20847c040ff817202243f282e10206027c06382e501ee0b6c1a9893b07fe39ec42a80ff1e4d083605483ff1cf502263f28089011624ec04240b985c2027c104808502d60a3a04fc09f15a6016a04fc3ed05c22b4c104808502d64454172820d112a0b6c04f83a3149e1d043a485330ed602e421782b71a1102e626580b9072620848af41f78c1a089a081c35304960b84081816b068e38ac0fb87bb09920b8422182e5041a2254159838509e50ace27583ed05c2445422184c9046a0b6c1728a4f0e821d243b5876501722084874424b85b6016c1018ad31629089e0958f951129040e17082e51562040c10a80850b82064c44a824b044e3192125c0c51721089e3d88bea82072b4c5aa4101881a2522065c2790c36102c8ce8e63125624bc081810107c6008c17b82f90f76089c383886704f20acc42d832104f20a3412586e70dca1b8c0658b5486430f8c13c87c884fb11a4382424f8fd218aa0dfc2dd049e0b6400d419587ce47da06cc5c5256620e446f4013837e0654009841b04fa082c06c845a837f001418a8005037e0d3c29686fd0a16004c0ca83870a06006c30282d900b60c8411780d9010a0e7c2858599129d0c8613c839f07d20bec06688e304660c840a486270ea10d3e08a82e5059d093635593c0832b027c0ca8115059e065412a8005037e)) (q (ReplayFast.packedGroup 6 0x5f43058183010a01dc096840d07d20e7c92a80a9085a18c40708186825b4b7c1f940e181fe1b32046c17d0c16060c0428077025a02343ae844f0d161f5408292550f4a0d94070408d810a001400a81bb037216f411b808d1dc604cc31d8d030a7504b60be8631002a182c0c1808500ee06ec0dc85bd03ca04b42c490590342069c2399011246a3bb20f2c08506b21d743ea810524aa0c341b28326837308041058b3c825b02140dd85e3230a45e493283131dda46646d586c105d204b48cf84e71ed5060e0be85c107420a9c0c688870306076c3bc863b020e06540dac0150fd106563a08918830705f42e0818d0bc2177c1d0859303b6085c0398c4482fb01dc1178013030505de4728375086d01de30680130c1e183403b815f810a08241094151a6360da4358414b87420bec45d83bd135105260098212828f0454095c0ff02f5040e782842723590096012845a820301e41fc4025802a00942af40fd869a0d24321854d06c5038e36786ca81bf3dbc73d80ad1ee1035606a8fbf1f920d047ea40d581aa3eec6fa8fca81ab34340ad8fc081a33f347ed83411f89032e6288396817f04ac44a40a58082347204fc20f02ed021e30f877121362422035c0870039015620188450809008e0d38084803b202c1be4015802a004c04f90dc802b00540028b9105ca02fc01181b90822004c34e80a500aa00743b68c650542162c2168c6707d2314c035401580260b9405f8005004606e434e87730822029402a801d02fa0054373876d172e0a842c5842d17320fa430c90ad05fa01aa011c0bf014a00740be801501a2001401186e70b0e46745c18201125a0214927818d172e150c5cc40238c36034400a87070f8602940f2801d000a2e441f38587182246740658023040224bc5f582f3010a219c1f483a5031a04041d6856c817f005406888a7014a015400a80d10026001435d80bf120a241c431886f11a6216c06a869d09ea1dcc38183b501be09e40ca828d182213c45f540df80261a743b9801d02fa00145c18161172e2e6430c90ac81ab2e8c6378279032902fe0528055002a004c05f8c6f04020d5c49d8888817f00540098d4509e9029600a8005017e029406a80d7961a1b9c5aa40d58f860074172801305b20fb45368e5b025e04cc09e850900f601f486a851d0846040c21587d71b2102fe0028013017e2c345378ba2817f004c06a801d002a001486a8b730d3a104431d8b5f054210b41f4876b164e1d9416240a581a2229c00a401d81be035c009801d085602fc052814d0515029605f801305ca00743f182d9014a1f5c06f80d703ca10ac07181470109038e002801303b607542e087d5049502fe00982e5003a1f8c16c80a526021f5c06b80df00aa00140f2842b002a034493e8a2f10ca0804042809d112e2e442fa80cb182223945f540a581be007405f842b002a0b9400980a50262038c04e808512e212e40a540e38d9a4e7418e40a592fe02140a681d50d9a4e743ea91cf1e1e009c8c9409f8026182c3f1842b05ca0b6400280a5013e048206fc0130c1600743f1842b05ca0b6400280df0242029206fc013003a1f8c21582e505b2001404fc12f0266133487088e7013e1f5c4fe40d7802600743f1842b002a034417282d9000a035c30590c316e62c3413c861b0d76398c41380fd0dc2133487088e702b2027c3eb937b0d35035e00e80d5002a034400280d7161a22dc5aa40d785ca007405f80130fc610ac211842905b2077c536860d020604bc09980d71b221b343eb897f029a021206bd37b0c3e1b6a06ac2e5000a1bf405f80130fc610ac2118429002a03445d18b730372101c35d8a6d02061cbc09993ef120a091c4318b30817f004c3f1842b084610a400a80d105ca0b6400287030e0e029437e81b900aa2dcc5368103025e04cc72a93ee814b089c009405581a2004c3f18005174609e400a842b05ca06e4637860911c60334100885b0466021448381491112171447a401d802a03441728013000a0074381870709ea2e8c86a90dd26322dcc37e81b918de21ec5c6401d802a004c00e861f014a18ec1dc86bb00aa04c465c405580260b64172861f0c5624ec042863b105602fc25684b300aa1a743eb40558026187c3158085017e4d0c33f86390c1a17841dc851b033230b4085812f09e205d486b8055005102fe78a81a720ed029600980a50d3a29bc05f8015273a0b9436680050026187c315863b1e2a023404285c1045608a43ea844f03aa0e8c61640bf802604c431d83b9010e2422052c015273a0b94366801305b2187c315930121aa4c6431d844f017e17041ab808d1e2a02947c590770342408a05fc00506aa092a00ec01505ca004c00e8357127602fa00ec013002a0b94002801d026618ec1dc80bf097212d443886fd05c502fe366939d23f5007683f81a71e390056172800517420b94071801305b202fc211842b002a007404280d5026608045b780df0206035c0a385a108ae27f425f4147873a1b34410808d1dad035e172801301a2038c0a880bf0846007404280d5000a0b64215813304022dbc08180d71cb60054214864926020a149e3851d03d64dec284871f1b21040e06b80131cb6077c16c8005028e214c1d3832481ab2a341bc401d802a004c17280e318da31dc00e8a8d01aa03345b7401d80260b9406880e302a2) (q (ReplayFast.packedGroup 6 0x17040b1402d810a003c04680190059023e047931724ca3bb2047cef9004e45e2016c013077200742e080150c3e43544848519021a1dac1c780ab04aa1cfc11483590059006600985c5017a183400c923f2631006600980bd0ed6183400281f103be17142e0880b08b200742ce801501a20e0c0e8892503e604bc1de83db07820f1413587730d5e11dc30f801921de17ec28882d104aa197401689b1011e0ff420e81f903f6222c90b88d31a7a03c464040d1802602f4306800503e217142e0880b003a364205ec0130b8a1704405801d002a001410f81ff08ee191c149823f01230e3c016401d802617042e28015026204cc04b80910392073c0828925017a03b44d48415020e03441bf801c820f4a4c0b2837c81a30e3c3b5810701a207e483a41078ed60e3c10d80d103f2417a076c133079e0c0437a8778817b04cc05e830121261de205ec0130b8a170409881c9012e075409d9304811b003c0098085000a04e417d83a1011a027404880bd0b8207240e7810502960b740ea86fd0d9a20840f491cd23224c5c8db40bd812204cc0988013000a3e641b580bd0ef203b42d740bd87420bec05e865707920f0494581c11c610236042800f0742004c09c808d03b60f940c4810711fe064c2b289188327004c31d816d000a054c425874903d206c449e8192820f0e8400981db03120f94076836b03320e8400981db07ca05b40c6810703260d6422b831b275e4a1c11581e70759064e009863b098a1d24115408d810a003c1d082fb002604e400285c50b82495411682dd032608bc114821f08ee1abc046422f8b8a0e8417d822f0d46023604682ba845f0e8417d93dd0d960ef492f81c506ed064e002880b07c208a412b834b032508b692a82fb002a1b3412a822903ab104c4058f9d2609041e4058013000a087c23b861f03aa1abc083857306f9087e03c819283ff001400988c50c3e07fa0ddc20516b1060e7e981f9030506de0e28595124902e68e680271e1900ee0d785671dfd003e042800f007602e400985c10b8a005400d8383040a2d9c5af8b3510421ab205cc03b0026005409c83a8801f004c4998085001e02e4009836b1056005413187411b5d02e6007803b010a02e40db41b987a62c9a0dbc013002a237c7c8883904a902e605c80130c76001416e82910e921d1c6b08187122208b205cc0130c7600140f482dd05221d246b0818712221f541af844f0d0e066c6b2802d066a4a8475080b91d9215540dd40d98c3a4ddc4a886ea801f00ec04280d9002a004c04b863b001e11440abc1870e92008206cc03b0026021400a809d0c76055c0c3874901b1055e10f8649002a004c04e863b001e0dac1c18005122219f4341815326ee187c23692b31bba17941d48c2d04560b740f387410832147c43d8107134211941ed8157040a06da0abc01502ae00d40dc8bb118562ff412c8c288457005400980d981b2095210fc0150026027431d800f2612290c9c28186801f003c006823d03ae03b41d441ff801a042c0ea41b18faa06c20f4c00503fd02ee05d85fa836306c477a8f091a1a3b9a0d8c1b123120d9c8ba41b1827e109c8d841ad804e4a848c4416987ca1f540c3415d9266004a084c01306aa4aca01dc08503d204240b48131002600ec0ca863a807705a409880130076187c360851d0e8218e201dc0130266073c49281c905ba27d4048809d02620054002837f08ee3e5c138864718a228bc01d833b02ba0e3c0ab85b722d642041a1912682d30274099813102d207240e78013124a001437e86cd104206b406b8fd6835b08140d84169813a005400983552065058e0ae81b08213058c04281e90026087c2e281090d9a06b41144109802a058c12a8085043e04244e4801502c60954042801303d2087c2e2800502d2187c08690d503a905a604281e9043e058c00a82550026171440580050c5e04340b481d5826a08ac9ea4169843e004c31880850b8a058c36680050469042600985c5002a07549f083750c3e0434355929d0fd204220b1c085002607a410f85c5035a001416e822f077e08a411987df0c6201a40b4816303aa4f84323895e82c702140f48013043e171411781ad045208cc3ef863100d205a43a0862f05ba0efc0028163026a147c26a80f9046b04e40f88d9082c701e4083851301da00a40b1852082d31e5c00a8011001a08f4653847703aa3144024816902da04d40ae838f0a2a055c73241ad88a21f540d642338026001486a931904561d2c99990351ff508be0098085043e17140f487490e7e08bc3488108845f004c39f87490191087e0f48013010a076c1f2813d033a01f410f863b044f1d240a9421f810a07a410f80130c1a0054819421f83b60f9409e819d00ea001410f813483ff07fc0d8420d802a08320f4c085002a07a4106c2550026170446f88391f2107fe10280d683d3004c2e0863b0e821d240f483e5030e10d43ea41e9802617041b5861d08dd07960ed83e5030e04f49b841bb97720924606414f829e05d44d890048373066c2738f4b1eae097c74141b796e60d745b340d781ae06da0d8c015003506860dc81b103423aaa0dcc3bb1fd5060e8e291a727c241920bed1e919ae472a096c12d231e472c0138f0a825b04b48c292a11dd904b6247813f1e0901de0be860b030602141058076811b0ef49434077811a) (ReplayFast.packedGroup 6 0x1f9402941578fc6014a0aac63b00a5054631c8052829b18d4029414b8c66014a0a4c63100a5051e3068052828b182c029413b891e44aa09cd2a123c504de9778052826b04d409b8f03035e3c4a09bc567004e474a09ad1971dd6335c8c1413386261b24781413180a6187c3b882cb0c85007e02984cd0c16187c00f827f277e491c1288c84825f22ac029403f807e014a095cb4b00a5048686a8052820724cc02940fb820603ec54841158db2014a078c253274d02063b989d680b713343118274801b2314006928080a705241c8811501e2014c040800501fe016c15682eb00a6057a06dc6832599005e0958121025e04c43f480670b860634206814d10a2085c04a809b01b626a418082eb002e05e2098c3a30fd104be03385c302a9048603385c3031a04bc3c7874f0242215a097c7e702570014033816f0b8618ea07dc89702062a92073d39d013f027c552407781ce2a42033c0fb00ce01dc7c8406781f617049778005031a04ac0ed821727e23114306827b00ce0fb49dd412b81f61704977818d012e075c3ea81570c7503ee002821301f6014c0a34125a73a029a090c3a301f7001415840f3a27a12dc89540f1800a04aa070c08f01e103365488a49019a294205ac3f70109019e7f2801680cb00142e2802514c9012e3f18d6e806b1c3c37e8034806f171492a4015802a0d6417d839f07d23ae416a401581fe1664109801504fa00da01fc1cd272210d201bc0ff05f60fa403480e1006e1bf4387812100c605dc160937a806f084c27880e100d200542b180bd009603fc55287e305f610341cf83e9060e0a1c169939d00ce02d407983d91a3e14c414c8107006e370c21b865f0b160a2201bc6df1bfa00fc857919322e63da47e08673006e088c34b8064807f03ec7bf8f451eda3ca434b803f00cb019423340fb89d22a4205ad37b02ed019e10980bd09e2012c17d839f07d20cc414f8295016a018a00ac2fb073e0fa400a80670249005600a88f1073e0fa410984f101fe0bec206812f07ca17140428c5116322e9c154853d065a03ec66d82d30e1d04be1cf83e906620bec022928b052a078412d8a830ffe2392092c21309e20054092839f07d20cc405e804b01fe2a9417d80bb02420a7c14a939d020e02d66968dd919be13a49aa401585f60e7c1f480b500ce0052090c6fd0e1e041a00ac0bb01c200541448c4526a201c44724015802a08a2079cdf91bb24c5c707406780ce4f5a05dc80b02ed02d610980bd09e2012c3f180ff05f610341cf83e9016a02ec2f3863107b2273c2cc80ff030e12ec03980f305d6143c34c40f385a6143c06d40bb817a084c05d82d312c205cc98180da81770fa405e839f081a0bec07f821309e21f8c02580b50dfa1c3c03183d90176328c1d680f281770bec1f4840d07b213c43f1839f024219241d6832d05720514142861f0175049607f859882430bec1f4840d07b203fc1cf925901e70ae417540b5912a0f5c3df83d5007a0cdc05a86fd0e1e3394092877b006a0eb43b340b585561a04151404b8fc603fc17d840d073e0fa407980f7265e31f40258029058e0b4c96e82d5066e02d42b0859901b6347c18d85e50bda01a428784bf26f610dc2c783ad06e502f61098fe5010a2a5c1038ad3154a396c0b38a8d0c1a0fa40578a9f11fa2f9c9ce8069017a04844bc847301520f72090c2130c1a23f464786fd254a1c3c93586cd1fad02f60ef83e9081a0bec2b093670166325a044c0891fca021405e820b059d02f60448fe506a502261098089017a05ac0298420817b057c044c2130e9a4844971808902f5024604880bc821b0ebc00e4109842a087459d4107820e04248db9317239904260d78341234d041e8c89175062645fa081c3df07fe31b206bc70f0406035a060c0c1149103e64b180d081e3040c8c240bd817a45fa076c581219d03460c581368183081416740bda34e109c77f409da0ca069c77f409181224c5c9328ee6812345d40138ef4811b16f48c2401ba0d2069c7824015839e172a002c015000a006a00cc0191dba453c9328cd722864f3c8b1402d99ae39dc2738ed8803b00b400e8027035e3b5a016d12d1da6159c8a3401d9da2335c89840199dba44dc013914e8027020c1148589034e418c0139052801f16f48be40058416007400280c1001e005400c81bf04a9003e3928005002a023400a800500261c94007802d0c5e093a016c01321ba001200fc60b024222ac00f893e80330064002401d803a2c04009802d0fbe001400a808d89ee0952016c013003a0014305866f160100760098005003a437200fc251001a11dc321401d800a00643e181b480331334009861f21ba1d1c3a088ab025e147a007c01325de0016042800f011a006400e815d000a02740998187009a03e400f802d031a3fe2016c15d003a004c04e812f026600149898187009a02f4209802d05ba03e405981e302a618ec00a83f50fd21da43de8d07034a024205ec0130c76005405e409d803a05740098005013a0344098818702a609149bd80ed0ed6024600a809081db3e640c681db1376054422840d1802618ec00a809d017b065412a409d85ba043409a809d041a0422016c13303c90076009863b0e9208ac3664019810a003c0468019002606dc05e4019810a003c046801d0026171400c802d247e08a445780bd8026)))) (q (q (ReplayFast.packedGroup 6 0x192c323897d08c504ee042816f129504ce66b917e824b41540d38ee6823712d4082411982ca0762086c1331dee335c8d540e791c219fc11440a5a37a335c77c40a18142029477c83451e0902969508367235902868e58f0b24ca46d2046c8970119020e04189dd19ae06aa00bc4750219000e3a38003002e05cc12986cd27c2001469182290d060a5a03cc1a501f1004e05f806e80071d1c40680050dfa004c001851d124203ec18880791f7a4e745528119054a3d9203cc34120b607e47e3400381f6004c00b86cd045201b40548c45130a02940b780bf03a6000c154833b00f20494187901922fa4e8c1644079a3a2086c8d4401384a61bf43668013000a03ec03c827b101a01dc073800f01a101e603c82a5022901e6002801301f1010e03c811a8027001422c801309b600fc054401381f61b3400b804302de2034042882100263bf2021c0fb02ae1b3400b8173101611dc03c82d30666147c36b86f70d0a066a00bc04302ba0014366880d030e005c054404380861b3402180a1028e06d2050c0a1000a03e2050c043101a005e0c380ef002e01cc129847680870014406874302c604ec0778459008600fc13d889506fe056a021c0ef00e602846d38011008603e2084c109152104ee3a1813a82b701bc03b81bb01a216f48c6413b901a061a077c13b01dd03e61fb8e4080df1dec03740f384f60172078c6a1040d03560d48071013600fc22c816f02f608fc1158593031a02560bd814d047e12ec0ca86cf0b2101c601f845902de05ec11f822b13ce164a037c181041e080c5a2404582de04da01fc04501e601bc35a803e80df2084022c16f046a03cc00b825b04ae00140378045230e45f401f80fb01fe03e2022c071008a0252038c16f01aa12c403840d582de05ec11f80f3012e16442c9912b215211140e3406f82de05ec0798155047e095c04b800500de026c01f84b10b22164c38681c1031a025419d80d91aee08ac06a40d98e7a088a06ac0d101a640542a991b2812b00841db406f82de01bc11a80f3002e096c11f8257012e001403380a301b201140788271076603ec27180ff00ed01c691f815480df03cc04b816f02f601bc9c08073012a01c49e180670bc2052c0e7815b01aa07e482e41cf839e08946fa826522090896132910c839f44ac6fa913a838f097488240f3808e03cc345824681e705ec0b7800502da12dc07990bf217a07fc2c687a9218903ce0bd816f000a05b421f8097038e44ec07981ff0b1a1ea48a041c7896e00140b68047039e071c05180710449071e0e784b702f605bc002816d038e08fc0c68951044b097488741cf8f5e05ec0b7800502da12dc8d781ff0b1a1eac8d9416d808e01cc25580a282b71b342cb86a302f6058c2e4413b82b60cd409d415b82b60d14247917282b745f468691a4827703bc0ad8df522dd00860788469004103c636680e382de1d240aa402182de05ec11f81550b22008433e8749269d00860bd816f047e16440aa80e301e204ec92f86cf012e058c25e8020827705ec0b7823f0b22055415380170276058c14186cd0ad212f209dc17b02de08fc2c8870d0d46038c07887950eb21b2c25e809706760ce41f78a2e81c703c40b7817b02da08fc0aa85930b2207043518123097a1b340b180e2824719f412340f182de063411f93c281b705140f184d0802f05bc0aa81cf028a03c40e780db047205bc0c3812302de08fc0bd80db0382164c12486af039e051407f822b0dfa0b4c00b86cf158e1e52091c00504ae017201fc16f007d036e06d8681024609d404b81cf028a04ec75a923a8277366413a40db84ea025c0b781d9039e051406d815501e209e425d822502761eb4077412382de09d40e7814501b600140aa80f104ee03fc11586fd05a6048c01f8855036103c63a180f084ef073c3b58275012e05bc0ec814501b6001413b84bb04f3163c1cb42778ed6034c1cb8375044909d60b781cf028a09d4406932904ea073c3418145101a05bc0aa823f02f612a43a1934f0b2109d60b78155039e05140c387430cf2094c6a086c4847301443bb413b847209d41a2813a84eb44b4686913883770f1c4b181bb1861032e35780ca84e3478c8c8848f239908e689d9145262e44ba029c23900a5012e025805281b303640294037806e014a032c06500a5071e0e3805283ef07dc02941e783ce014a0f6c1ed00a506a60d48052810f021c02940fd81fa014a135c93b00a508c611880528087010c029426384fe014a12dcadd00a50966976805284af482c02942559212014a127c34900a50326064805284970c6402942498652014a0b0c16100a5091e1fd8052848b0ee4029423f9f32014a11ac36b00a508ce18f8052845f10f4029422d926a014a115c76d00a5088e21a8052843f2954029421d915e014a10bca6f00a508564f08052842722d4029420d927e014a103c64300a50816473805283ff425c02941fb91fa014a0f9c84300a507c634e805283d3437402941e59cb6014a0ebd0e100a50756280805283a322c402941cf9f22014a0e6cb8b00a506fe5368052836f2a3402941b5a066014a0d8c91900a5069649280528333111c0294195a5ca014a0c9d2b300a5062e93a805282f7187402941738c5e014a0b7c5c100a505ae2df805282cf187c02941658b8a014a0b1c7df00a5057e310805282bb) (q (ReplayFast.packedGroup 6 0x46201ac021006a1bf4354803f000a02fc027840f057e1e5c3c9876901ae018a027c03f004222ca01ac03f00420b4c4594013845604dc027803f0012001454f8021154a1e5c14e803500260b4c03d86bb23cd013e01f8009000a2a7c0108aa5017e025c0278137002a004c02c82d30d7601ec8a8839314cd01ee4fb87d704b1016637e80f70e1e02747bd404f807e001454f802102ae08c40e68399028a1dac46686fd0e1e013a028d14d06f64bea004c03f000a02fc004813700b2064c13585e50bce061c0a9842b08da07740ed813d00a205e40ce89cf0ac1016602c803f026e00244a5818680b3054c004c23f0012011401080590325013e00991ea801300fc0108045095208541158009075a06f2004c6a500424e9c01f807b03b601f40ee813d033a0554214807b03b601f40c985e70bca059c09b81dd027a08d401085990ed622fc0bc804f014a002415580050042035c18b40a584424a4a03dc42b02a9011601086cc807f008401f80450d9901c605388cc808b008401f807100f6088a01fc0a5008a029401f845902de03540774045808a035408240a7840606e2052c0a5085605bc0aa40a582de04dc0b7816902de0354994409d819a027406380c516a9027606680c71721026e2a485ca812b022405a407b8d9a29c433e821e80df042c12a4065800a0084037808500ca04da037c06f04120e6a037c02101f20694037889500f61dac0698989260605fc826406f804207ec0a3876b02f601bc03d84750416053a03dc021075d01be010808500ca07fa033d035213e1e4a023cd6d045100de0a284cd06e6081a010c0370406008201bc047006e06a401081c31685011e1078021800a00dc0d482cf004202fc1784037808e00dc0aa8067012e089a033c037008e0084037809700cd01be0aa8691124206c2033c021006e061c09b894a808f00dc023802100ce01bc0c380cb09b501be4fb87490259019e033804780f6025401b8021008e203c04e404782a6011c229868700de0e5a04ac07b012a00140238d1d0409025601b807b02a603c49c9407b806e04dc010894a80f3061c1bf914c80cf00dc0aa80ef12420962010c17b02de07fc03c8021043a01e4010843102de1d740338163000a11440f98ffd05fe084c3e981d480cf008403c844f08621d74033816f0d9e0bfc1cb815d00f625141d4407b80f20084218875d02de019c22786cf05fe0574082835f000a030403b83ff018e037a03cc02102de038c0c3807901dd00860b2802100f607742348153097a0144091407b82ca08fc0aa81e7013600fc22c93c3031a036404a407988b200fa010c16503da025c0b2818d265206a401083a880df0eb41168c2c80bb091428f4037800a05bc05f80ff00b900ae7768cd72331007600280a88027168c54b40118026004400e92ab0396062447088ff1b21004e0088079040e001444a85cb0396004403c806f25560d7c406844f086200dc1d6802b1042004c18480ff00f6029c07d8e3b1365022e0b3851880f3209440f894b03fa075c3fa8145127101be00e815f082a01bc2c48375049a1f72037c01d02be1ef4002801100de05bc2bf816100f2064406d845080f30134028807880df007420a815f000a004495588e10b96072c0e2818900de1a1c3b3853d11fe1b4a037c15f0676208418488cd023a08ec6c8402b821a474c78992652375007600e801100de00aa03dc00500224aac47081b700f60bb419d406f80de05bc990407b8ed62334181830880df0074008823d00571144816812e803b001400892ab11c213fc026835f12a613e49e2864700d200740cb81cb0dd2364200ed3c511c205bc2c283d10786228c6ee833d00f60eac4a34011800a348c1148589272e08a440f87f50b12202c1ba821900fa4f04034824f002203fc07d801d033a05dc628882123a23bf404588cc803b08a42c4881f0fea202c1ba821900d2093c00880ff01f622540f8801d026a01f409e80e5036602140c282111042022c77e4011845216249e086471016207c0158011027a050c6c8824304820a6c58c402b8452162444a881f06ea4f043288647026a01f4015819d017e0dbc03740918172029404892651e2902e68ea91ad0d923c12048c313014900ee05c803b0266024205cc03b01723bd477f83131e1902e605c8cd724ca46da05cd1cd0d92469a04ec26907c900ee080809d007602e2080c09d024a040409c8eff091e3c240a48f1a827302740928101027e009c8e2814923b5049665880271c2904060c9932300c604040928eab03f23a3a092c0630326040404e80270b3a1a9422c8182813b018c04e8181027604940978053009a056c917813882b7014c2668145107e056a09dce431bbe19f421c4125827606048bf81ad013a46449918125030245fc04e91910d223f0c0d6932303f24152092c16f024a021209dc94b03020274238819b27c21f5409d875d203e068c838419b8eba04e609c91cc830302747738f0d026719f4227867d08aa04ba04ec09d1dce04cc78483351dfd04ce099858903021f540d0813a830304cc2bd8cb100c6093a099ccb100c6056c4a5409d99ae04cc0d5809d1296018c0c0409d8336335c2c4809c8357335c05691c4833702b40cd88e104da436a0cdccd700c604ec70a819b034f15ec127419b80c604ec0c0ce1502b704bc127804d278a) (ReplayFast.packedGroup 6 0x3e40448147022a26d41d7876b033e034c07589c525f23eda012c0050129008e07f800505cd004e00281030169004600285f70bf217c49da93a9009a1742006c7bf0a9a093a000c005000200440548001801a004c00086b50122008c78281af1dda009404287d50619009665e86b5004a0242011c0130d6a01a42b38cd7230a388401180130061009600980690047069c2e5400180023c1478a80230d4a001c013402380023c5495d80011e2a1b3439f800d00023c540128f050d9a00ac77c875d1dda00ec271801301da008c65e800501fe01740348043028e0422015c459004f1d74047402580023c540068cbd1e0a01a4012808f0cfa00d2012c00d028a004c01540238026006e00380848003003400091d50036001c191401b801a0384366801301da388401b801b010900060068001004a00cc00980e101da1b340138ded004600de352814500a6133439b805b14bd00ce932800d00d219f43ae80331c0e00d60098207049e1b3404d835a8067004c3ae8145005703b40a84025804e004c0158025006302143ea8082804b003400985cb1ca2024403481a6801b0284096800d004a00c48ea92a11e2900c605683351e090096050812d001a05f4785400d801a05ec0a581450eb900360e8800c803b00240124001a0d207a40aa8001003a3ac466b802720ee1d7482c401d8002004c00e4001806a416401884b9095e41dc83080330002138c272907d1e6e010400282a503ea03d426a825480671cb4395907d20fe366493e904104c2411a018c03520b2004c0428eb1006612b483b80310e4a1cb4395907d20fe001428b8f8d023e2a442728f37054a1bf2018c66b1d6200e479b8031061900ce758803520c208a40198005006e3e3428e811f0e7e2a9201bc03300be0d2c823869f02520152019c725000a03ec01b907d02aa00d425684b920b2418475884e30ce200cc5488171023e411c1a58f8c806f001407d8167006e052c2f182e90dfa4ccc045829f069612c4820904704be3ac201bc679000a03ec0b384ad097225049378eb1208e1bec14f825f208100d625a84b320ee3ac40f4835904da4102018ceb100923554136826f04ce4104828904700fe2102017c20904022902005c0130b95001e0b3800700164f3c0a2802f094e0532017c01300d2001c0058031099a059c0a2814d006a172c4708815107d002e0038167028a49cc0058073008200bc257814c805f0014051400b800a00bc018800b1b22014c0a2927303d20a94575402f828a014c00381670d4a19e4349814c800f081c009800700a6024c01b40078026081c10281e9006204dc01f803d000e0014098802f266e3642003c1e9040e04dc01e8005000d00f639e80ce800f08140098137007e081c0f48031000e00f46c88131266d001e0a28159040a004c09b803f0062001c9fa8d90800f081c0f48007028a05640268045040a03f499b4045840a004c09b803f040e07a401881450892039c2e58d910cce4cda01fc1450b9e01840ac4007802608140f081e3000e1b84029814502b20134014806d00ea228c68d8025028a077c00386e102b213340f081e300a60134014806f01f100de102814524e6173c1144035800a05b2018c03126f6059c1d84031840a02ac103401f80122b2c104800514cd002e029800b0315004e002800901e5004600281e902aa059408d802103ee002404f80d1011a01da004c051000a00d40048165004200440af8157039a012c3b5807107d605440a280fb0dfa035c8eb4011800a00fc44a8051006a004c00481650042011400f80570d9a2084008832d06fa1dac038937b20ea15bc8dc401f800a00d4009800902ca00fc0108031003e00c4004803f075a059401086cd008a0144002803500ce035c227803b039201ac0834031801200fc1d6925902ca00843668013116601140288005006a0e644108173002200c407d844f009e02ec02388e480630d8401b81d700624fda02bc045081a014400280130012059401f802100ae1b344108e4f1c9a474c07d80631ffa01ea022c009008a05944104045807e00243cb8035000a01640098165004201e49ca8ffd008a393c726807b01f6474a03dc167049e1334197820c80f300240b280210d9a00fc3cb8035000a01647278e4d23a6018e00280130012059401080fb040a08cc0ad4059853a080c1824051874a002401080050856059401a88210ed601c436691fe806b00fc00280be802700fc00982d9017d004e00981e9000a0514022800902ca00fc01082d3085604c4008826304a220a401a84db0bb611da027c07123a101160048165008900d60a2840f001200fc1f483a512260b4c7fb8173099a250a009c2d9004200240b280fb05a6027402c4009804204dc0028009007e004c05f803504062dba01ac52f04062d52004c1930bce04dc0aa8429084608ac01f8009000a02fc04b8035008202c49928087016606c44fb86ab00a100d609b8155085208ac01f8009012e013c0d8819913ee00d48a6404f8326179c2f281550852108c01f8009012e018c84982cb057a09641ec85f313ee013c03c4063832608ac01f8009000a00847fe885500f6018c12c84bb26020652031c00900da064c01f8005012e2154010822b00f6055421184290bce044c05b846b00a345342f7805080b31bf407b80d71ee5013e2b481eb0286))) (q (ReplayFast.packedGroup 4 0x960028007152216f400c8009010a08dc01d81052311008e0028aa9000a001c00c8009010a085c093401980320b3a010c59d0325006600c8005083609ec1784019800e09ca00bc005001202640028009119a1dac0ba9020802700141008a3280230014004827a801b04ac49481be8017008c0b387170026004494193bd099a009c0878111002e077c06e800b0896129c2358029001a014a00bc00504961d1c0f4400d801a0caa008c02305ae001401080ff01f2001401180110222043c0108025002e0bbc0d288db1542048416189aa802f0014012814703be008c008810f003203fc01080850026173c9799365192608a400b80052752063c15a9156804b051c01180110222043c07f802107020eba008c0230e2e004c0b3802126661474012801102a1009600284af0151004600280230026008438b851d06da059c28f84d5003203fc0428025192603dc07a8011045e005e00b803101d1009600280230026008438b851d06da059c28f84d5003203fc0428025037e069417780c3033e0b7c08b8747152207bc032802c804b001401080f8803303fc0108019004a0eba00cc021010a0e743a48021002600ac0118717019212b400c403182d61542015c005067d009e16b8022802704dc010815502ba004a011c00701fe001401080850046) (q (ReplayFast.packedGroup 3 0x59c00c8001000e00240428023152e000c0f283ed017a003400f88cd027a05041ca840b0c3602bc8758081153d000e0028019149200240094001800a2a5c0028001153e001c00c8009010a02bc0114001801600140038aa5273a000400186cd0016001400380fb152247343878a97004e003a000c005004a006400480070002162c00a81e507da02f409e800c802b002c0028aa5273a1b3400280230032001c90080170efa00545394025800a002c00c800700120214552802507e21b349ce91e8804b001454b80050016001c0018019001202145488aa5046e16f4012870f273a169c013c019000e08743ae8945002d) (ReplayFast.packedGroup 1 0x80110006006a000c0030002001400e8b428003080c0004005841e0002001c2090003001400380190012021400085b50042051c0174001800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36732 : (runProg 6 (evenMask 217) (s36732,get4 s36732 0) p36732).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [60] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 58] [60] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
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
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h60 h62 h64 h79 h80 h84 h88 h103 h104 h106 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s36732 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3328,Z7241,(R u1 Z3 1)⟩,⟨(R u16 (R u15 Z778 15) 16),(R Z4671 u106 106),(R Z7842 u64 64),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u29 Z1564 29),Z5657,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2331 45),Z6588,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z139,Z3591,Z7395,Z139⟩,⟨(R u93 Z1082 93),Z4859,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1822,(R (R Z5862 u62 62) u126 126),Z1822,Z1822⟩,⟨(R u113 Z2553 113),Z6726,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3824,Z7583,(R u15 Z314 15)⟩,⟨(R u93 Z1292 93),(R (R Z5056 u62 62) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1969,Z6132,Z1969,Z1969⟩,⟨(R Z2786 u126 126),(R Z6859 u104 104),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u15 Z531 15),Z4154,(R Z7745 u104 104),(R u15 Z531 15)⟩,⟨Z1412,Z5449,Z1412,Z1412⟩,⟨Z2220,Z6406,Z2220,Z2220⟩,⟨Z3018,(R Z7026 u64 64),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3386,Z7280,(R u65 Z29 65)⟩,⟨(R u16 Z803 16),Z4737,(R u16 Z803 16),(R u16 Z803 16)⟩,⟨Z1639,Z5711,Z1639,Z1639⟩,⟨(R u109 Z2411 109),(R (R Z6626 u64 64) u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z189,Z3641,Z7517,Z189⟩,⟨(R u88 Z1135 88),Z4894,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1838,Z5996,Z1838,Z1838⟩,⟨(R u113 Z2602 113),Z6758,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3866,(R Z7622 u64 64),(R u16 Z362 16)⟩,⟨Z1336,Z5118,Z1336,Z1336⟩,⟨(R (R u103 Z2028 103) u104 104),Z6190,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u103 Z2833 103),(R Z6883 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u16 Z566 16),Z4345,(R Z7767 u64 64),(R u16 Z566 16)⟩,⟨Z1442,(R (R Z5504 u62 62) u126 126),Z1442,Z1442⟩,⟨Z2244,Z6438,Z2244,Z2244⟩,⟨(R u60 Z3056 60),Z7092,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3472,(R Z7319 u64 64),(R u65 Z62 65)⟩,⟨(R Z932 u84 84),(R Z4761 u106 106),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1723,(R (R Z5752 u62 62) u126 126),Z1723,Z1723⟩,⟨(R u49 Z2491 49),Z6654,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z250,Z3689,Z7534,Z250⟩,⟨(R u88 Z1179 88),Z4975,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1868,Z6032,Z1868,Z1868⟩,⟨Z2660,(R Z6805 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z441 65),Z4008,Z7702,(R u65 Z441 65)⟩,⟨Z1360,Z5144,Z1360,Z1360⟩,⟨(R Z2055 u39 39),Z6250,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u88 Z2875 88),(R Z6951 u104 104),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z593,Z4520,(R Z7790 u64 64),Z593⟩,⟨(R u93 Z1486 93),(R (R Z5575 u62 62) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2275,Z6516,Z2275,Z2275⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7131,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3533,(R Z7369 u64 64),(R u1 Z99 1)⟩,⟨(R u20 Z993 20),Z4827,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1787 u39 39),(R Z5797 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2519 113),Z6690,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z285,Z3735,Z7550,Z285⟩,⟨(R u88 Z1242 88),Z5015,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1935,Z6080,Z1935,Z1935⟩,⟨Z2734,(R Z6840 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z485,Z4066,Z7721,Z485⟩,⟨Z1392,(R Z5177 u106 106),Z1392,Z1392⟩,⟨Z2162,Z6362,Z2162,Z2162⟩,⟨(R u60 Z2949 60),Z6987,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4583 u62 62) u126 126),(R (R Z7817 u64 64) u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1503 29),Z5612,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2314 109),Z6556,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3299,Z7165,Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3339,Z7248,(R u1 Z15 1)⟩,⟨(R u16 (R u15 Z782 15) 16),Z4689,(R Z7847 u64 64),(R u16 (R u15 Z782 15) 16)⟩,⟨(R u29 Z1568 29),Z5667,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2338 45),(R Z6600 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u20 Z158 20),Z3613,(R Z7493 u104 104),(R u20 Z158 20)⟩,⟨Z1114,Z4864,Z1114,Z1114⟩,⟨Z1826,(R (R Z5871 u62 62) u126 126),Z1826,Z1826⟩,⟨(R u113 Z2557 113),Z6735,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z332,Z3828,Z7591,Z332⟩,⟨Z1309,Z5097,Z1309,Z1309⟩,⟨(R Z1973 u104 104),Z6146,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2808 u39 39),Z6864,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z546,Z4170,Z7749,Z546⟩,⟨(R u20 Z1418 20),Z5468,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2224,Z6412,Z2224,Z2224⟩,⟨Z3041,Z7039,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3417,(R Z7286 u64 64),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4741,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u88 Z1647 88),(R Z5718 u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2435,Z6632,Z2435,Z2435⟩⟩,⟨⟨(R Z193 u84 84),Z3647,Z7522,(R Z193 u84 84)⟩,⟨Z1140,(R (R Z4903 u62 62) u126 126),Z1140,Z1140⟩,⟨Z1847,Z6004,Z1847,Z1847⟩,⟨(R u113 Z2612 113),Z6772,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3881,(R Z7632 u64 64),(R u16 Z371 16)⟩,⟨Z1345,Z5128,Z1345,Z1345⟩,⟨Z2043,Z6207,Z2043,Z2043⟩,⟨Z2843,Z6895,Z2843,Z2843⟩⟩,⟨⟨(R u16 Z571 16),Z4368,(R Z7773 u104 104),(R u16 Z571 16)⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5519 u62 62) u126 126),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u60 Z2250 60),(R Z6448 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3066 60),Z7097,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3498,Z7348,(R u65 Z66 65)⟩,⟨(R u20 Z941 20),(R (R Z4766 u62 62) u126 126),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1750,(R (R Z5759 u62 62) u126 126),Z1750,Z1750⟩,⟨(R u113 Z2507 113),Z6662,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z263,Z3707,(R Z7538 u64 64),Z263⟩,⟨(R u88 Z1183 88),Z4986,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u45 Z1879 45),Z6046,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2677 u84 84),Z6812,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z459,(R Z4024 u106 106),(R Z7707 u104 104),Z459⟩,⟨Z1374,Z5152,Z1374,Z1374⟩,⟨(R u109 Z2121 109),Z6270,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u88 Z2884 88),Z6955,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z600,Z4536,(R Z7801 u104 104),Z600⟩,⟨(R u93 Z1490 93),(R (R Z5582 u62 62) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6532 u64 64),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R Z3235 u64 64),Z7138,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3563,(R (R Z7376 u64 64) u104 104),(R u1 Z103 1)⟩,⟨(R u20 Z1003 20),Z4839,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u103 Z1796 103),(R (R Z5809 u62 62) u126 126),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2524 49),(R Z6707 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z289,Z3758,Z7554,Z289⟩,⟨(R u88 (R Z1249 u84 84) 88),(R Z5022 u106 106),(R u88 (R Z1249 u84 84) 88),(R u88 (R Z1249 u84 84) 88)⟩,⟨Z1943,Z6094,Z1943,Z1943⟩,⟨(R Z2755 u62 62),Z6845,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z496,Z4099,(R Z7726 u64 64),Z496⟩,⟨Z1396,Z5182,Z1396,Z1396⟩,⟨Z2197,(R Z6371 u104 104),Z2197,Z2197⟩,⟨(R (R Z2994 u124 124) u126 126),Z6995,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z696 u13 13),Z4608,(R Z7822 u64 64),(R Z696 u13 13)⟩,⟨(R u93 Z1527 93),Z5620,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2318 109),Z6562,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3312 u124 124) u126 126),Z7181,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,(R Z7256 u64 64),(R u65 Z21 65)⟩,⟨(R u16 (R u15 Z786 15) 16),(R (R Z4704 u62 62) u126 126),(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u93 Z1583 93),(R (R Z5678 u62 62) u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2383 45),(R Z6608 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z172,Z3617,Z7498,Z172⟩,⟨(R Z1119 u24 24),(R (R Z4874 u62 62) u126 126),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1830,Z5960,Z1830,Z1830⟩,⟨(R u49 Z2578 49),Z6748,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3854,(R Z7606 u104 104),(R u103 Z345 103)⟩,⟨Z1323,Z5103,Z1323,Z1323⟩,⟨(R u103 Z2015 103),Z6154,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2819 103),Z6871,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z558,(R (R Z4182 u62 62) u126 126),Z7754,Z558⟩,⟨(R u20 Z1427 20),(R (R Z5479 u62 62) u126 126),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2236,Z6422,Z2236,Z2236⟩,⟨Z3045,Z7084,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3455,Z7311,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4746,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5732 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2473,Z6638,Z2473,Z2473⟩⟩,⟨⟨(R u65 Z221 65),Z3654,Z7526,(R u65 Z221 65)⟩,⟨(R Z1169 u24 24),Z4915,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1854,Z6012,Z1854,Z1854⟩,⟨(R u113 Z2616 113),(R Z6778 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3885,Z7691,(R u88 Z385 88)⟩,⟨Z1349,Z5133,Z1349,Z1349⟩,⟨Z2047,Z6214,Z2047,Z2047⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6909 u104 104),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4442 u106 106),Z7777,(R u16 Z576 16)⟩,⟨(R u29 Z1469 29),Z5533,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2256 60),Z6500,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7106 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,(R Z7352 u64 64),(R u65 Z70 65)⟩,⟨Z980,(R (R Z4811 u62 62) u126 126),Z980,Z980⟩,⟨(R Z1760 u106 106),(R (R (R Z5772 u62 62) u106 106) u126 126),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2511 113),(R Z6670 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z269,Z3715,(R Z7542 u104 104),Z269⟩,⟨Z1200,(R (R Z5000 u62 62) u126 126),Z1200,Z1200⟩,⟨(R u109 Z1906 109),Z6060,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2681,Z6829,Z2681,Z2681⟩⟩,⟨⟨Z472,Z4036,Z7712,Z472⟩,⟨Z1382,Z5160,Z1382,Z1382⟩,⟨Z2150,Z6286,Z2150,Z2150⟩,⟨(R u113 Z2921 113),(R Z6963 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z607,(R (R Z4547 u62 62) u126 126),(R Z7805 u104 104),Z607⟩,⟨(R u93 Z1494 93),(R Z5591 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2297 45),(R Z6540 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3246,(R Z7146 u104 104),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3570,Z7383,(R u65 Z117 65)⟩,⟨(R (R u20 Z1010 20) u24 24),Z4845,(R (R u20 Z1010 20) u24 24),(R (R u20 Z1010 20) u24 24)⟩,⟨(R u103 Z1808 103),(R (R (R Z5841 u62 62) u106 106) u126 126),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2528 49),Z6714,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z294,Z3762,Z7558,Z294⟩,⟨(R u88 (R Z1253 u84 84) 88),(R Z5036 u106 106),(R u88 (R Z1253 u84 84) 88),(R u88 (R Z1253 u84 84) 88)⟩,⟨Z1948,Z6102,Z1948,Z1948⟩,⟨Z2770,Z6849,Z2770,Z2770⟩⟩,⟨⟨Z506,(R (R Z4113 u62 62) u126 126),Z7734,Z506⟩,⟨Z1403,Z5189,Z1403,Z1403⟩,⟨Z2210,Z6380,Z2210,Z2210⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7010 u104 104),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z719 u80 80),Z4619,Z7830,(R Z719 u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z5641 u62 62) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2322 109),(R Z6570 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3317,Z7202,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3376,(R Z7266 u104 104),(R u65 Z25 65)⟩,⟨(R u16 Z791 16),(R (R Z4716 u62 62) u126 126),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R Z1604 u79 79),(R (R Z5700 u62 62) u126 126),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z6620 u104 104),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩⟩,⟨⟨Z180,Z3633,Z7513,Z180⟩,⟨(R u88 Z1125 88),(R Z4888 u106 106),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1834,Z5978,Z1834,Z1834⟩,⟨(R u49 Z2588 49),Z6754,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3860,Z7612,(R u16 Z355 16)⟩,⟨Z1330,Z5110,Z1330,Z1330⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6168 u64 64),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2827 103),Z6876,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z562,Z4187,(R Z7758 u64 64),Z562⟩,⟨(R u60 (R u20 Z1431 20) 60),(R (R Z5497 u62 62) u126 126),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2240,Z6430,Z2240,Z2240⟩,⟨(R Z3049 u124 124),Z7088,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3462,Z7315,(R u1 Z42 1)⟩,⟨Z926,Z4756,Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5741 u62 62) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6644,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨(R u65 Z233 65),Z3672,(R Z7530 u64 64),(R u65 Z233 65)⟩,⟨(R Z1173 u24 24),Z4961,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1864,Z6022,Z1864,Z1864⟩,⟨(R u60 Z2645 60),Z6799,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u1 Z408 1),Z3992,(R Z7697 u104 104),(R u1 Z408 1)⟩,⟨Z1356,Z5138,Z1356,Z1356⟩,⟨(R Z2051 u39 39),(R Z6232 u64 64),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2868,Z6946,Z2868,Z2868⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4464 u62 62) u126 126),Z7784,(R u16 Z582 16)⟩,⟨(R u29 Z1477 29),(R Z5552 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2261 60),Z6508,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7127 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3527,(R Z7361 u64 64),(R u1 Z89 1)⟩,⟨(R Z986 u84 84),(R Z4819 u106 106),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1765,Z5779,Z1765,Z1765⟩,⟨(R u113 Z2515 113),Z6680,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z276,Z3722,Z7546,Z276⟩,⟨(R u88 Z1235 88),Z5007,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1924,(R Z6072 u104 104),Z1924,Z1924⟩,⟨(R u113 Z2714 113),Z6834,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z480,Z4048,Z7716,Z480⟩,⟨Z1388,(R Z5172 u106 106),Z1388,Z1388⟩,⟨Z2157,Z6350,Z2157,Z2157⟩,⟨(R u113 Z2934 113),(R Z6970 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4563 u106 106),(R Z7810 u104 104),(R Z614 u80 80)⟩,⟨(R u93 Z1499 93),(R Z5601 u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2303 45),Z6546,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3260,Z7159,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3577,Z7389,(R u65 Z127 65)⟩,⟨(R u29 Z1044 29),(R Z4852 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1818,(R (R (R Z5852 u62 62) u106 106) u126 126),Z1818,Z1818⟩,⟨(R u113 Z2549 113),Z6721,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z298,Z3773,(R Z7565 u64 64),Z298⟩,⟨(R u29 Z1261 29),(R (R Z5045 u62 62) u126 126),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1957,Z6120,Z1957,Z1957⟩,⟨(R Z2782 u126 126),(R Z6855 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z510 u106 106),Z4118,(R Z7740 u64 64),(R Z510 u106 106)⟩,⟨Z1408,Z5438,Z1408,Z1408⟩,⟨Z2214,Z6392,Z2214,Z2214⟩,⟨(R u60 Z3004 60),Z7016,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R Z4659 u106 106),(R Z7836 u64 64),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u29 Z1554 29),(R (R Z5648 u62 62) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2326 109),Z6578,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3322,(R Z7207 u104 104),Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3333,Z7243,(R u1 Z4 1)⟩,⟨(R u16 (R u15 Z779 15) 16),Z4679,Z7844,(R u16 (R u15 Z779 15) 16)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5658,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u45 Z2333 45),Z6592,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z141,Z3593,Z7490,Z141⟩,⟨(R u93 Z1088 93),(R Z4861 u106 106),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1823,(R (R Z5864 u62 62) u126 126),Z1823,Z1823⟩,⟨(R u113 Z2554 113),Z6729,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3825,(R Z7587 u64 64),(R u15 Z317 15)⟩,⟨(R u93 Z1293 93),Z5088,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1970,(R Z6138 u104 104),Z1970,Z1970⟩,⟨Z2787,(R Z6861 u104 104),Z2787,Z2787⟩⟩,⟨⟨Z536,Z4156,(R Z7746 u104 104),Z536⟩,⟨Z1413,(R (R Z5452 u62 62) u126 126),Z1413,Z1413⟩,⟨Z2221,Z6407,Z2221,Z2221⟩,⟨Z3025,Z7028,Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3395,(R Z7282 u64 64),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4738,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u88 Z1641 88),Z5712,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6628 u64 64) u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3642,Z7519,(R Z190 u84 84)⟩,⟨(R u88 Z1136 88),(R (R Z4896 u62 62) u126 126),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1839,(R Z5998 u104 104),Z1839,Z1839⟩,⟨(R u113 Z2603 113),Z6759,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3868,Z7625,(R u16 Z364 16)⟩,⟨Z1337,(R Z5120 u106 106),Z1337,Z1337⟩,⟨(R u103 Z2029 103),(R Z6202 u104 104),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2835,Z6887,Z2835,Z2835⟩⟩,⟨⟨Z567,(R (R Z4362 u62 62) u126 126),(R Z7769 u104 104),Z567⟩,⟨Z1445,(R (R Z5508 u62 62) u126 126),Z1445,Z1445⟩,⟨(R u60 Z2245 60),Z6440,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3060 60),Z7093,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3488,Z7322,(R u65 Z63 65)⟩,⟨(R Z933 u84 84),Z4762,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1734,(R Z5754 u106 106),Z1734,Z1734⟩,⟨(R u49 Z2493 49),Z6656,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z256,Z3690,Z7535,Z256⟩,⟨(R u88 Z1180 88),(R (R Z4977 u62 62) u126 126),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z1869 u104 104),Z6034,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2666,Z6807,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z446 65),Z4012,(R Z7704 u64 64),(R u65 Z446 65)⟩,⟨Z1368,(R (R Z5146 u62 62) u126 126),Z1368,Z1368⟩,⟨Z2056,Z6254,Z2056,Z2056⟩,⟨Z2877,Z6952,Z2877,Z2877⟩⟩,⟨⟨Z594,(R Z4526 u106 106),(R Z7797 u104 104),Z594⟩,⟨(R u93 Z1487 93),Z5577,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2277,Z6518,Z2277,Z2277⟩,⟨Z3211,Z7132,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3536,(R Z7371 u104 104),(R u1 Z100 1)⟩,⟨(R u20 Z997 20),(R Z4831 u106 106),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1788 u39 39),(R Z5798 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2521 113),Z6694,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z286,Z3737,(R Z7551 u64 64),Z286⟩,⟨(R u88 Z1243 88),Z5016,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z1936,Z6082,Z1936,Z1936⟩,⟨Z2738,Z6841,Z2738,Z2738⟩⟩,⟨⟨Z486,Z4078,(R Z7722 u64 64),Z486⟩,⟨Z1393,Z5178,Z1393,Z1393⟩,⟨Z2189,Z6366,Z2189,Z2189⟩,⟨(R u60 Z2960 60),(R Z6991 u64 64),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4596 u106 106),Z7818,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1505 29),Z5613,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2315 109),Z6558,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3300,(R Z7166 u64 64),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3351,(R Z7249 u104 104),(R u1 Z18 1)⟩,⟨(R u16 (R u15 Z783 15) 16),Z4691,(R Z7848 u64 64),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z5670 u62 62) u126 126),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u109 Z2357 109),(R Z6603 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u20 Z160 20),Z3614,Z7494,(R u20 Z160 20)⟩,⟨(R Z1116 u24 24),(R (R Z4866 u62 62) u126 126),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1827,Z5954,Z1827,Z1827⟩,⟨(R u113 Z2558 113),Z6737,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3829,Z7592,(R u103 Z333 103)⟩,⟨Z1315,Z5098,Z1315,Z1315⟩,⟨(R Z1974 u104 104),Z6148,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2809,(R Z6868 u64 64),Z2809,Z2809⟩⟩,⟨⟨Z547,Z4172,Z7751,Z547⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5469,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2225,Z6416,Z2225,Z2225⟩,⟨Z3042,Z7054,Z3042,Z3042⟩⟩⟩,⟨⟨⟨Z35,Z3422,Z7307,Z35⟩,⟨(R u113 (R u65 Z866 65) 113),Z4742,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u88 Z1650 88),Z5719,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u16 Z2453 16),Z6634,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z194,Z3649,(R Z7523 u104 104),Z194⟩,⟨Z1146,Z4910,Z1146,Z1146⟩,⟨Z1848,Z6006,Z1848,Z1848⟩,⟨(R u113 Z2613 113),Z6774,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z376 u24 24),Z3882,Z7688,(R Z376 u24 24)⟩,⟨Z1346,Z5129,Z1346,Z1346⟩,⟨Z2044,Z6208,Z2044,Z2044⟩,⟨Z2846,(R Z6900 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u16 Z572 16),Z4374,(R Z7774 u104 104),(R u16 Z572 16)⟩,⟨(R (R Z1463 u84 84) u124 124),Z5522,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u60 Z2252 60),Z6494,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3067 60),Z7101,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3500,Z7349,(R u65 Z67 65)⟩,⟨(R u20 Z943 20),Z4767,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1751,(R Z5768 u106 106),Z1751,Z1751⟩,⟨(R u113 Z2508 113),Z6664,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z264,Z3708,(R Z7539 u104 104),Z264⟩,⟨(R u88 Z1184 88),(R (R Z4989 u62 62) u126 126),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u45 Z1880 45),Z6050,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6813,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z463,Z4028,(R Z7709 u104 104),Z463⟩,⟨Z1377,Z5153,Z1377,Z1377⟩,⟨(R u109 Z2122 109),Z6272,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2887 u104 104),Z6957,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z601,Z4540,(R (R Z7802 u64 64) u104 104),Z601⟩,⟨(R u93 Z1491 93),(R (R Z5586 u62 62) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6534,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3237,Z7139,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3564,Z7377,(R u1 Z104 1)⟩,⟨(R u20 Z1004 20),Z4840,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u103 Z1797 103),Z5810,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2525 49),(R Z6708 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z290,Z3759,Z7555,Z290⟩,⟨(R u88 (R Z1250 u84 84) 88),Z5024,(R u88 (R Z1250 u84 84) 88),(R u88 (R Z1250 u84 84) 88)⟩,⟨Z1945,Z6096,Z1945,Z1945⟩,⟨Z2757,Z6846,Z2757,Z2757⟩⟩,⟨⟨Z497,Z4100,Z7730,Z497⟩,⟨Z1400,Z5183,Z1400,Z1400⟩,⟨Z2198,(R Z6372 u104 104),Z2198,Z2198⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z7000 u64 64),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z714,(R (R Z4614 u62 62) u126 126),Z7824,Z714⟩,⟨(R u93 Z1528 93),(R (R Z5623 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2319 109),Z6564,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7183,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,(R Z7257 u104 104),(R u65 Z22 65)⟩,⟨(R u16 (R u15 Z787 15) 16),Z4706,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u93 Z1590 93),Z5693,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2385 45),(R Z6610 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z174,Z3619,Z7499,Z174⟩,⟨(R Z1121 u24 24),Z4875,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1831,Z5962,Z1831,Z1831⟩,⟨(R u49 Z2579 49),Z6750,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z347 u79 79),Z3856,(R Z7607 u104 104),(R Z347 u79 79)⟩,⟨Z1327,Z5105,Z1327,Z1327⟩,⟨(R u103 Z2016 103),Z6156,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2821 103),Z6872,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4183 u62 62) u126 126),Z7755,(R Z559 u79 79)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5480,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2237,Z6424,Z2237,Z2237⟩,⟨(R Z3046 u124 124),Z7085,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3456,(R Z7312 u104 104),(R u1 Z39 1)⟩,⟨Z883,(R (R Z4749 u62 62) u126 126),Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5733 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2482 u104 104),Z6640,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨(R u65 Z226 65),Z3656,Z7527,(R u65 Z226 65)⟩,⟨(R Z1170 u24 24),Z4916,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1858,Z6016,Z1858,Z1858⟩,⟨(R u113 Z2617 113),Z6793,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3886,Z7692,(R u88 Z391 88)⟩,⟨Z1350,Z5134,Z1350,Z1350⟩,⟨Z2048,Z6223,Z2048,Z2048⟩,⟨(R (R Z2865 u24 24) u64 64),Z6911,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u16 Z577 16),Z4447,Z7779,(R u16 Z577 16)⟩,⟨(R u29 Z1470 29),(R (R Z5540 u62 62) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2257,(R Z6502 u104 104),Z2257,Z2257⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7120 u104 104),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3508,Z7356,(R u65 Z71 65)⟩,⟨(R Z983 u84 84),Z4812,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1761,(R Z5773 u106 106),Z1761,Z1761⟩,⟨(R u113 Z2512 113),(R Z6672 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z270,Z3716,(R Z7543 u104 104),Z270⟩,⟨(R u88 Z1229 88),Z5002,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6064,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2682 49),(R Z6831 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z475,(R (R Z4042 u62 62) u126 126),Z7713,Z475⟩,⟨Z1383,Z5161,Z1383,Z1383⟩,⟨Z2151,Z6288,Z2151,Z2151⟩,⟨(R u113 Z2927 113),Z6965,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z611,(R (R Z4548 u62 62) u126 126),(R Z7806 u104 104),Z611⟩,⟨(R u93 Z1495 93),Z5593,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2298 45),Z6542,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3255,(R Z7147 u104 104),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3572,Z7384,(R u65 Z118 65)⟩,⟨(R (R u20 Z1011 20) u24 24),(R (R Z4847 u62 62) u126 126),(R (R u20 Z1011 20) u24 24),(R (R u20 Z1011 20) u24 24)⟩,⟨(R u103 Z1809 103),(R Z5843 u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2529 49),Z6717,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z295,Z3763,Z7559,Z295⟩,⟨Z1254,(R Z5037 u106 106),Z1254,Z1254⟩,⟨Z1949,Z6106,Z1949,Z1949⟩,⟨Z2772,Z6850,Z2772,Z2772⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4114 u62 62) u126 126),Z7735,(R Z507 u106 106)⟩,⟨Z1404,(R (R Z5192 u62 62) u126 126),Z1404,Z1404⟩,⟨Z2211,Z6382,Z2211,Z2211⟩,⟨Z2999,(R Z7011 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R Z720 u80 80),Z4620,(R Z7831 u64 64),(R Z720 u80 80)⟩,⟨(R u93 Z1534 93),Z5643,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2323 109),(R Z6572 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3318,Z7204,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3380,(R Z7269 u104 104),(R u65 Z26 65)⟩,⟨(R u16 Z792 16),(R (R Z4730 u62 62) u126 126),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1606,Z5701,Z1606,Z1606⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z6622 u104 104),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩⟩,⟨⟨Z182,Z3635,(R Z7514 u104 104),Z182⟩,⟨(R u88 Z1132 88),Z4889,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1835,Z5986,Z1835,Z1835⟩,⟨(R u49 Z2589 49),Z6755,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z357,Z3861,(R Z7617 u64 64),Z357⟩,⟨Z1331,(R (R Z5113 u62 62) u126 126),Z1331,Z1331⟩,⟨(R (R u103 Z2025 103) u104 104),Z6170,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2829 103),(R Z6877 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z563 u79 79),Z4326,Z7760,(R Z563 u79 79)⟩,⟨(R u60 Z1432 60),Z5499,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2241,Z6432,Z2241,Z2241⟩,⟨(R Z3050 u124 124),Z7089,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3463,Z7316,(R u1 Z43 1)⟩,⟨Z927,Z4757,Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5742,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6646,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨(R u65 Z239 65),Z3674,(R Z7531 u104 104),(R u65 Z239 65)⟩,⟨(R u88 Z1175 88),(R (R Z4964 u62 62) u126 126),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z1865 u104 104),Z6024,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u60 (R u20 Z2646 20) 60),Z6800,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨(R u1 Z420 1),Z3996,Z7698,(R u1 Z420 1)⟩,⟨Z1357,Z5139,Z1357,Z1357⟩,⟨(R Z2052 u39 39),Z6238,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u88 Z2870 88),Z6948,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u16 Z583 16),Z4510,Z7785,(R u16 Z583 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5555,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u60 Z2262 60),Z6510,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7128,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3528,(R Z7362 u104 104),(R u1 Z90 1)⟩,⟨Z988,Z4822,Z988,Z988⟩,⟨Z1773,(R (R Z5781 u62 62) u126 126),Z1773,Z1773⟩,⟨(R u113 Z2516 113),Z6682,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z281,Z3725,Z7547,Z281⟩,⟨(R u88 Z1236 88),(R (R Z5010 u62 62) u126 126),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1925,Z6074,Z1925,Z1925⟩,⟨(R u113 Z2719 113),Z6835,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z481,Z4050,Z7718,Z481⟩,⟨Z1389,(R Z5173 u106 106),Z1389,Z1389⟩,⟨Z2158,Z6352,Z2158,Z2158⟩,⟨(R u113 Z2939 113),Z6982,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z616 u80 80),Z4566,(R (R Z7811 u64 64) u104 104),(R Z616 u80 80)⟩,⟨Z1500,Z5603,Z1500,Z1500⟩,⟨(R u45 Z2306 45),Z6548,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3261,Z7160,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3578,Z7390,(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),Z4854,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1819,(R (R Z5855 u62 62) u126 126),Z1819,Z1819⟩,⟨(R u113 Z2550 113),(R Z6723 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z299,Z3813,(R Z7566 u64 64),Z299⟩,⟨(R u93 Z1281 93),Z5047,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1960,Z6126,Z1960,Z1960⟩,⟨Z2783,(R Z6856 u104 104),Z2783,Z2783⟩⟩,⟨⟨(R Z511 u106 106),Z4134,(R Z7741 u104 104),(R Z511 u106 106)⟩,⟨Z1409,(R (R Z5441 u62 62) u126 126),Z1409,Z1409⟩,⟨Z2217,Z6394,Z2217,Z2217⟩,⟨(R u60 Z3005 60),Z7017,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u16 (R u15 Z733 15) 16),(R (R (R Z4666 u62 62) u106 106) u126 126),(R Z7839 u64 64),(R u16 (R u15 Z733 15) 16)⟩,⟨(R u29 Z1555 29),(R (R Z5652 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2328 109),Z6580,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3323,Z7208,Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3335,Z7245,(R u1 Z5 1)⟩,⟨(R u16 (R u15 Z780 15) 16),(R (R Z4686 u62 62) u126 126),(R Z7845 u64 64),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u29 Z1566 29),(R (R Z5661 u62 62) u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2334 45),Z6596,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u20 Z147 20),Z3594,Z7491,(R u20 Z147 20)⟩,⟨Z1091,Z4862,Z1091,Z1091⟩,⟨Z1824,Z5865,Z1824,Z1824⟩,⟨(R u113 Z2555 113),(R Z6730 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3826,Z7588,(R Z323 u39 39)⟩,⟨Z1304,Z5090,Z1304,Z1304⟩,⟨(R Z1971 u104 104),(R Z6140 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2789,(R (R Z6862 u64 64) u104 104),Z2789,Z2789⟩⟩,⟨⟨Z541,Z4165,(R (R Z7747 u64 64) u104 104),Z541⟩,⟨(R u20 Z1415 20),(R (R Z5462 u62 62) u126 126),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2222,Z6408,Z2222,Z2222⟩,⟨Z3037,Z7029,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3412,Z7284,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4739,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u88 Z1643 88),Z5713,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u109 Z2420 109),Z6630,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3644,Z7520,(R Z191 u84 84)⟩,⟨(R u88 Z1137 88),(R (R Z4899 u62 62) u126 126),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1844,(R Z6000 u104 104),Z1844,Z1844⟩,⟨(R u113 Z2604 113),(R Z6763 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z366,Z3875,(R Z7626 u64 64),Z366⟩,⟨Z1341,Z5122,Z1341,Z1341⟩,⟨Z2041,(R Z6204 u104 104),Z2041,Z2041⟩,⟨Z2840,Z6890,Z2840,Z2840⟩⟩,⟨⟨Z569,(R (R Z4363 u62 62) u126 126),(R Z7770 u104 104),Z569⟩,⟨Z1451,Z5512,Z1451,Z1451⟩,⟨Z2246,Z6444,Z2246,Z2246⟩,⟨(R u60 Z3061 60),(R Z7094 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3489,Z7325,(R u65 Z64 65)⟩,⟨Z934,Z4763,Z934,Z934⟩,⟨Z1735,Z5756,Z1735,Z1735⟩,⟨(R u49 Z2505 49),Z6658,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z261,Z3691,Z7536,Z261⟩,⟨(R u88 Z1181 88),Z4980,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z1870 u104 104),Z6036,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2675 u124 124),(R Z6810 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4016,(R Z7705 u104 104),(R u65 Z447 65)⟩,⟨Z1369,Z5147,Z1369,Z1369⟩,⟨Z2083,Z6258,Z2083,Z2083⟩,⟨(R u88 Z2879 88),Z6953,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z595,(R Z4527 u106 106),(R Z7798 u104 104),Z595⟩,⟨(R u93 Z1488 93),(R (R Z5579 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2286,Z6520,Z2286,Z2286⟩,⟨(R Z3233 u64 64),Z7134,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3538,(R Z7372 u104 104),(R u1 Z101 1)⟩,⟨(R u20 Z998 20),Z4833,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1789,(R (R (R Z5800 u62 62) u106 106) u126 126),Z1789,Z1789⟩,⟨Z2522,Z6702,Z2522,Z2522⟩⟩,⟨⟨Z287,Z3739,Z7552,Z287⟩,⟨(R u88 Z1247 88),Z5017,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z1937,Z6084,Z1937,Z1937⟩,⟨Z2747,Z6842,Z2747,Z2747⟩⟩,⟨⟨Z488,Z4080,Z7724,Z488⟩,⟨Z1394,Z5179,Z1394,Z1394⟩,⟨Z2191,Z6368,Z2191,Z2191⟩,⟨(R u60 Z2962 60),(R Z6993 u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z671,Z4602,Z7820,Z671⟩,⟨(R u29 Z1506 29),(R (R Z5615 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2316 109),Z6559,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3310,Z7174,Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3352,Z7251,(R u65 Z19 65)⟩,⟨(R u16 (R u15 Z784 15) 16),(R (R Z4702 u62 62) u126 126),(R Z7852 u64 64),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u93 Z1580 93),(R Z5673 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2359 109),(R Z6604 u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u20 Z161 20),Z3615,Z7495,(R u20 Z161 20)⟩,⟨(R Z1117 u24 24),Z4870,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1828,Z5956,Z1828,Z1828⟩,⟨Z2574,Z6742,Z2574,Z2574⟩⟩,⟨⟨(R u103 Z336 103),Z3830,Z7598,(R u103 Z336 103)⟩,⟨Z1321,(R (R Z5100 u62 62) u126 126),Z1321,Z1321⟩,⟨Z1975,Z6150,Z1975,Z1975⟩,⟨(R Z2810 u39 39),Z6869,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z548,Z4174,Z7752,Z548⟩,⟨(R u20 Z1424 20),(R (R Z5471 u62 62) u126 126),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2229,(R Z6418 u104 104),Z2229,Z2229⟩,⟨Z3043,(R Z7067 u64 64),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3427,Z7309,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4744 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1655 u80 80),Z5720,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2456 u64 64),Z6635,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3651,Z7524,(R u1 Z195 1)⟩,⟨Z1148,Z4911,Z1148,Z1148⟩,⟨Z1852,Z6008,Z1852,Z1852⟩,⟨(R u113 Z2614 113),Z6775,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z380,Z3883,(R Z7689 u104 104),Z380⟩,⟨Z1347,(R Z5131 u106 106),Z1347,Z1347⟩,⟨Z2045,Z6210,Z2045,Z2045⟩,⟨Z2852,Z6903,Z2852,Z2852⟩⟩,⟨⟨Z573,Z4402,(R (R Z7775 u64 64) u104 104),Z573⟩,⟨(R (R Z1464 u84 84) u124 124),Z5527,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2253,Z6496,Z2253,Z2253⟩,⟨(R u60 Z3068 60),Z7102,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3501,Z7350,(R u65 Z68 65)⟩,⟨Z962,Z4799,Z962,Z962⟩,⟨Z1754,(R Z5769 u106 106),Z1754,Z1754⟩,⟨(R u113 Z2509 113),Z6666,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z267,Z3710,(R Z7540 u104 104),Z267⟩,⟨Z1186,Z4997,Z1186,Z1186⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6052,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6815,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z466,Z4030,(R Z7710 u104 104),Z466⟩,⟨Z1380,(R (R Z5155 u62 62) u126 126),Z1380,Z1380⟩,⟨(R u109 Z2128 109),Z6274,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2893,(R Z6958 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z605,(R (R Z4545 u62 62) u126 126),(R Z7803 u104 104),Z605⟩,⟨(R u93 Z1492 93),Z5587,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2293 u124 124),Z6536,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3242,Z7142,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3566,Z7379,(R u65 Z115 65)⟩,⟨(R u20 Z1005 20),Z4843,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u103 Z1798 103),(R (R Z5812 u62 62) u126 126),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2526 49),(R Z6712 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z291,Z3760,(R Z7556 u64 64),Z291⟩,⟨(R u88 Z1251 88),Z5025,(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨Z1946,(R Z6098 u64 64),Z1946,Z1946⟩,⟨Z2763,(R Z6847 u64 64),Z2763,Z2763⟩⟩,⟨⟨Z499,Z4102,(R Z7731 u64 64),Z499⟩,⟨Z1401,(R (R Z5185 u62 62) u126 126),Z1401,Z1401⟩,⟨Z2199,Z6374,Z2199,Z2199⟩,⟨(R (R Z2996 u106 106) u124 124),Z7003,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z715,(R (R Z4615 u62 62) u126 126),Z7825,Z715⟩,⟨(R u93 Z1529 93),(R (R (R Z5636 u62 62) u106 106) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2320 109),(R Z6566 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3314 u126 126),Z7185,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,Z7262,(R u65 Z23 65)⟩,⟨(R u16 Z788 16),(R (R Z4714 u62 62) u126 126),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u93 Z1592 93),(R (R Z5696 u62 62) u126 126),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z6612 u104 104),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩⟩,⟨⟨Z176,Z3620,(R Z7500 u64 64),Z176⟩,⟨(R u88 Z1122 88),(R Z4885 u106 106),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1832,Z5966,Z1832,Z1832⟩,⟨(R u49 Z2586 49),Z6751,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z353,Z3858,(R Z7609 u104 104),Z353⟩,⟨Z1328,Z5106,Z1328,Z1328⟩,⟨(R u103 Z2021 103),Z6158,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2822,(R Z6873 u64 64),Z2822,Z2822⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z4184 u62 62) u126 126),Z7756,(R Z560 u79 79)⟩,⟨(R u60 Z1429 60),(R Z5489 u106 106),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2238,Z6426,Z2238,Z2238⟩,⟨(R Z3047 u124 124),Z7086,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3458,Z7313,(R u1 Z40 1)⟩,⟨(R u20 Z894 20),Z4754,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5734 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6642,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨(R u65 Z227 65),Z3660,Z7528,(R u65 Z227 65)⟩,⟨(R Z1171 u24 24),Z4917,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1859,Z6018,Z1859,Z1859⟩,⟨Z2628,Z6795,Z2628,Z2628⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3976,Z7694,(R (R Z401 u80 80) u104 104)⟩,⟨Z1354,(R (R Z5136 u62 62) u126 126),Z1354,Z1354⟩,⟨Z2049,Z6224,Z2049,Z2049⟩,⟨(R (R Z2866 u24 24) u64 64),Z6918,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4462 u62 62) u126 126),(R Z7781 u64 64),(R u16 Z578 16)⟩,⟨(R u29 Z1473 29),Z5546,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2258 60),(R Z6504 u104 104),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7123,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3510,Z7357,Z87⟩,⟨(R Z984 u84 84),Z4816,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1762 u106 106),Z5774,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2513 113),Z6674,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z273,Z3718,(R Z7544 u104 104),Z273⟩,⟨(R u88 Z1230 88),(R Z5005 u106 106),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6068,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2708 113),Z6832,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z477,(R (R Z4043 u62 62) u126 126),Z7714,Z477⟩,⟨Z1384,(R (R Z5163 u62 62) u126 126),Z1384,Z1384⟩,⟨Z2152,(R Z6290 u64 64),Z2152,Z2152⟩,⟨(R u113 Z2928 113),Z6966,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z612 u80 80),Z4552,(R (R Z7807 u64 64) u104 104),(R Z612 u80 80)⟩,⟨(R u93 Z1497 93),Z5594,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2299 45),Z6543,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3258,Z7152,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3574,Z7385,(R u65 Z125 65)⟩,⟨(R u20 Z1013 20),Z4848,(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨(R u103 Z1810 103),(R (R (R Z5845 u62 62) u106 106) u126 126),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2530 49),Z6718,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z296,Z3765,(R Z7560 u64 64),Z296⟩,⟨(R u29 Z1255 29),(R (R (R Z5040 u62 62) u106 106) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1950,Z6114,Z1950,Z1950⟩,⟨Z2773,Z6851,Z2773,Z2773⟩⟩,⟨⟨(R Z508 u106 106),(R (R Z4115 u62 62) u126 126),Z7736,(R Z508 u106 106)⟩,⟨Z1406,Z5422,Z1406,Z1406⟩,⟨Z2212,Z6384,Z2212,Z2212⟩,⟨(R u60 Z3000 60),(R Z7013 u104 104),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4649 u106 106),(R Z7832 u64 64),(R Z721 u80 80)⟩,⟨(R Z1552 u126 126),(R (R Z5645 u62 62) u126 126),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2324 109),Z6574,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3319,Z7205,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3382,(R (R Z7271 u64 64) u104 104),(R u65 Z27 65)⟩,⟨(R u16 Z794 16),(R (R Z4731 u62 62) u126 126),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5703 u62 62) u126 126),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2409 109),(R Z6623 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z185,Z3637,Z7515,Z185⟩,⟨(R u88 Z1133 88),Z4890,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1836,Z5990,Z1836,Z1836⟩,⟨(R u49 Z2590 49),(R Z6756 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3863,Z7618,(R u16 Z358 16)⟩,⟨Z1333,Z5116,Z1333,Z1333⟩,⟨(R (R u103 Z2026 103) u104 104),Z6178,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u103 Z2830 103),(R Z6880 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z564 u79 79),Z4334,Z7761,(R Z564 u79 79)⟩,⟨(R u60 (R u20 Z1433 20) 60),(R (R Z5501 u62 62) u126 126),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨Z2242,Z6434,Z2242,Z2242⟩,⟨(R u60 Z3054 60),Z7090,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3465,Z7317,(R u1 Z44 1)⟩,⟨(R Z930 u84 84),Z4758,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5745 u62 62) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6648,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z244,Z3675,Z7532,Z244⟩,⟨(R u88 Z1177 88),Z4967,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z1866 u104 104),(R Z6026 u64 64),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u20 Z2647 20),Z6801,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u65 Z434 65),Z4000,Z7699,(R u65 Z434 65)⟩,⟨Z1358,(R Z5141 u106 106),Z1358,Z1358⟩,⟨(R Z2053 u39 39),Z6239,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2871,Z6949,Z2871,Z2871⟩⟩,⟨⟨(R u16 Z584 16),Z4514,(R Z7786 u64 64),(R u16 Z584 16)⟩,⟨(R u93 Z1484 93),(R (R Z5557 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2264,Z6512,Z2264,Z2264⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7129 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3530,Z7364,(R u1 Z91 1)⟩,⟨(R u20 Z991 20),(R (R Z4824 u62 62) u126 126),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1774,(R (R Z5784 u62 62) u126 126),Z1774,Z1774⟩,⟨(R u113 Z2517 113),Z6684,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z282,Z3729,Z7548,Z282⟩,⟨(R u88 Z1237 88),Z5012,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z1927,Z6075,Z1927,Z1927⟩,⟨(R u113 Z2720 113),(R Z6838 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z482,Z4051,Z7719,Z482⟩,⟨Z1390,(R Z5174 u106 106),Z1390,Z1390⟩,⟨Z2159,Z6358,Z2159,Z2159⟩,⟨Z2942,(R Z6984 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R Z617 u80 80),Z4567,(R (R Z7814 u64 64) u104 104),(R Z617 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z5606 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6550,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3263,(R Z7162 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3579,(R Z7391 u64 64),(R u65 Z129 65)⟩,⟨(R u93 Z1076 93),(R (R Z4857 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1820,Z5856,Z1820,Z1820⟩,⟨(R u113 Z2551 113),Z6724,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,Z3816,(R Z7580 u104 104),Z300⟩,⟨(R u93 Z1286 93),(R (R Z5049 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1967,Z6128,Z1967,Z1967⟩,⟨(R Z2784 u126 126),(R Z6857 u104 104),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z512,Z4146,(R Z7742 u104 104),Z512⟩,⟨Z1410,Z5443,Z1410,Z1410⟩,⟨Z2218,(R Z6398 u64 64),Z2218,Z2218⟩,⟨(R u60 Z3006 60),Z7022,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4667 u62 62) u106 106) u126 126),Z7840,(R u15 Z741 15)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5654,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨Z2329,Z6582,Z2329,Z2329⟩,⟨Z3325,Z7209,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3337,(R Z7247 u64 64),(R u1 Z12 1)⟩,⟨(R u16 (R u15 Z781 15) 16),(R (R Z4687 u62 62) u126 126),Z7846,(R u16 (R u15 Z781 15) 16)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5662,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u45 Z2336 45),(R Z6598 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u20 Z153 20),Z3596,Z7492,(R u20 Z153 20)⟩,⟨Z1095,Z4863,Z1095,Z1095⟩,⟨Z1825,(R (R Z5868 u62 62) u126 126),Z1825,Z1825⟩,⟨(R u113 Z2556 113),Z6734,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3827,(R Z7589 u104 104),(R u103 Z330 103)⟩,⟨Z1307,(R Z5095 u106 106),Z1307,Z1307⟩,⟨(R Z1972 u104 104),Z6142,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2796,Z6863,Z2796,Z2796⟩⟩,⟨⟨Z542,Z4167,Z7748,Z542⟩,⟨(R u60 Z1417 60),Z5464,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2223,Z6410,Z2223,Z2223⟩,⟨Z3038,(R Z7030 u64 64),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3413,Z7285,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4740,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1645,(R (R Z5715 u62 62) u126 126),Z1645,Z1645⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6631,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3645,(R Z7521 u64 64),(R Z192 u84 84)⟩,⟨Z1138,Z4900,Z1138,Z1138⟩,⟨Z1846,Z6002,Z1846,Z1846⟩,⟨(R u113 Z2605 113),Z6768,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3880,Z7630,(R u16 Z368 16)⟩,⟨Z1344,(R (R Z5125 u62 62) u126 126),Z1344,Z1344⟩,⟨Z2042,Z6206,Z2042,Z2042⟩,⟨Z2841,(R Z6893 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4364 u62 62) u126 126),(R Z7771 u104 104),(R u16 Z570 16)⟩,⟨(R Z1460 u84 84),Z5516,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u60 Z2248 60),(R Z6446 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3062 60),Z7096,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3491,(R Z7331 u64 64),(R u65 Z65 65)⟩,⟨Z936,Z4764,Z936,Z936⟩,⟨Z1736,Z5757,Z1736,Z1736⟩,⟨(R u113 Z2506 113),Z6660,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z262,Z3696,Z7537,Z262⟩,⟨(R u88 Z1182 88),Z4985,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1871,Z6038,Z1871,Z1871⟩,⟨(R (R Z2676 u84 84) u124 124),Z6811,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z455,(R Z4023 u106 106),(R Z7706 u104 104),Z455⟩,⟨Z1370,Z5148,Z1370,Z1370⟩,⟨(R u45 Z2084 45),Z6266,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u88 Z2881 88),Z6954,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z599,Z4534,(R Z7800 u104 104),Z599⟩,⟨(R u93 Z1489 93),Z5580,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6524,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R Z3234 u64 64),(R Z7137 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3540,(R Z7374 u104 104),(R u1 Z102 1)⟩,⟨(R u20 Z999 20),(R (R Z4836 u62 62) u126 126),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1791 u39 39),(R (R Z5805 u62 62) u126 126),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2523 49),Z6704,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z288,Z3756,Z7553,Z288⟩,⟨(R u88 (R Z1248 u84 84) 88),(R (R Z5019 u62 62) u126 126),(R u88 (R Z1248 u84 84) 88),(R u88 (R Z1248 u84 84) 88)⟩,⟨Z1940,Z6088,Z1940,Z1940⟩,⟨Z2750,Z6843,Z2750,Z2750⟩⟩,⟨⟨Z491,Z4086,Z7725,Z491⟩,⟨Z1395,(R (R Z5181 u62 62) u126 126),Z1395,Z1395⟩,⟨Z2194,(R Z6370 u104 104),Z2194,Z2194⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z6994,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z682 16),Z4606,Z7821,(R u16 Z682 16)⟩,⟨(R u29 Z1508 29),(R Z5618 u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2317 109),Z6560,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3311 u124 124) u126 126),Z7177,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3353,Z7254,(R u65 Z20 65)⟩,⟨(R u16 (R u15 Z785 15) 16),(R (R Z4703 u62 62) u126 126),(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u93 Z1581 93),Z5675,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2364 109),(R Z6606 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z163,Z3616,Z7496,Z163⟩,⟨(R Z1118 u24 24),Z4871,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1829,Z5958,Z1829,Z1829⟩,⟨Z2575,Z6743,Z2575,Z2575⟩⟩,⟨⟨(R u103 Z342 103),Z3831,Z7599,(R u103 Z342 103)⟩,⟨Z1322,Z5101,Z1322,Z1322⟩,⟨(R Z1976 u104 104),Z6152,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u103 Z2816 103),Z6870,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z554,Z4176,(R Z7753 u64 64),Z554⟩,⟨(R u60 Z1426 60),Z5476,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2235,(R Z6420 u104 104),Z2235,Z2235⟩,⟨Z3044,Z7082,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3451,Z7310,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4745,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5723 u62 62) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2467,Z6636,Z2467,Z2467⟩⟩,⟨⟨(R u1 Z206 1),Z3653,Z7525,(R u1 Z206 1)⟩,⟨Z1167,(R Z4914 u106 106),Z1167,Z1167⟩,⟨Z1853,Z6010,Z1853,Z1853⟩,⟨(R u113 Z2615 113),Z6776,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3884,Z7690,(R u88 Z382 88)⟩,⟨Z1348,Z5132,Z1348,Z1348⟩,⟨Z2046,Z6212,Z2046,Z2046⟩,⟨(R (R Z2862 u24 24) u64 64),Z6906,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z574,Z4418,Z7776,Z574⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5530 u62 62) u126 126),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u60 Z2254 60),Z6498,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3072 60),Z7104,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3505,Z7351,(R u65 Z69 65)⟩,⟨Z979,Z4808,Z979,Z979⟩,⟨(R Z1759 u106 106),(R Z5770 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2510 113),Z6668,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z268,Z3712,(R Z7541 u104 104),Z268⟩,⟨Z1193,Z4998,Z1193,Z1193⟩,⟨(R u109 Z1905 109),Z6058,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z6817 u64 64),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z471,Z4032,(R (R Z7711 u64 64) u104 104),Z471⟩,⟨Z1381,(R Z5158 u106 106),Z1381,Z1381⟩,⟨(R Z2133 u106 106),Z6278,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2895 49),Z6961,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z606,(R (R Z4546 u62 62) u126 126),(R Z7804 u104 104),Z606⟩,⟨(R u93 Z1493 93),Z5589,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6538 u104 104),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3245,(R Z7145 u104 104),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3568,Z7381,(R u65 Z116 65)⟩,⟨(R u20 Z1009 20),Z4844,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1799,(R (R Z5816 u62 62) u126 126),Z1799,Z1799⟩,⟨(R u49 Z2527 49),Z6713,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z293,Z3761,Z7557,Z293⟩,⟨(R u88 (R Z1252 u84 84) 88),(R (R Z5027 u62 62) u126 126),(R u88 (R Z1252 u84 84) 88),(R u88 (R Z1252 u84 84) 88)⟩,⟨Z1947,(R Z6100 u64 64),Z1947,Z1947⟩,⟨Z2764,(R Z6848 u104 104),Z2764,Z2764⟩⟩,⟨⟨Z502,Z4104,(R Z7733 u104 104),Z502⟩,⟨Z1402,(R (R Z5188 u62 62) u126 126),Z1402,Z1402⟩,⟨Z2209,Z6378,Z2209,Z2209⟩,⟨(R (R Z2997 u106 106) u126 126),(R Z7009 u104 104),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4616 u62 62) u126 126),(R Z7826 u64 64),(R Z718 u80 80)⟩,⟨(R u93 Z1531 93),(R Z5637 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2321 109),(R Z6568 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7187 u64 64),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3375,(R Z7265 u104 104),(R u65 Z24 65)⟩,⟨(R u16 Z789 16),(R (R Z4715 u62 62) u126 126),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1594 93),Z5698,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2394 45),(R Z6616 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z178,Z3632,Z7512,Z178⟩,⟨(R u88 Z1124 88),(R (R (R Z4887 u62 62) u106 106) u126 126),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1833,Z5974,Z1833,Z1833⟩,⟨(R u49 Z2587 49),Z6753,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z354,Z3859,(R (R Z7611 u64 64) u104 104),Z354⟩,⟨Z1329,(R Z5108 u106 106),Z1329,Z1329⟩,⟨(R u103 Z2022 103),(R Z6166 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2823 103),Z6875,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z561 u79 79),Z4186,Z7757,(R Z561 u79 79)⟩,⟨(R u20 Z1430 20),(R (R (R Z5492 u62 62) u106 106) u126 126),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2239,Z6428,Z2239,Z2239⟩,⟨(R Z3048 u124 124),(R Z7087 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3460,Z7314,(R u1 Z41 1)⟩,⟨Z908,Z4755,Z908,Z908⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5736 u62 62) u106 106) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2484 u80 80),Z6643,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u65 Z232 65),Z3671,Z7529,(R u65 Z232 65)⟩,⟨(R Z1172 u24 24),(R (R Z4919 u62 62) u126 126),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1860,Z6020,Z1860,Z1860⟩,⟨(R u60 (R u20 Z2643 20) 60),(R Z6798 u104 104),(R u60 (R u20 Z2643 20) 60),(R u60 (R u20 Z2643 20) 60)⟩⟩,⟨⟨Z406,Z3980,(R Z7696 u64 64),Z406⟩,⟨Z1355,Z5137,Z1355,Z1355⟩,⟨Z2050,Z6226,Z2050,Z2050⟩,⟨Z2867,(R Z6931 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z580,(R (R Z4463 u62 62) u126 126),Z7782,Z580⟩,⟨(R u29 Z1474 29),(R (R Z5549 u62 62) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 Z2259 60),Z6506,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7125,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3512,Z7359,Z88⟩,⟨(R Z985 u84 84),Z4817,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1763 u106 106),(R (R Z5777 u62 62) u126 126),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2514 113),Z6678,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z275,Z3719,(R (R Z7545 u64 64) u104 104),Z275⟩,⟨(R u88 Z1231 88),Z5006,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u109 Z1917 109),(R Z6070 u104 104),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2713 113),Z6833,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z478,(R (R Z4044 u62 62) u126 126),Z7715,Z478⟩,⟨Z1385,Z5164,Z1385,Z1385⟩,⟨Z2156,(R Z6292 u64 64),Z2156,Z2156⟩,⟨(R u113 Z2933 113),Z6969,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z613 u80 80),Z4554,(R Z7809 u104 104),(R Z613 u80 80)⟩,⟨(R u93 Z1498 93),(R (R Z5596 u62 62) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2302 45),Z6544,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3259,Z7158,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3575,(R Z7387 u64 64),(R u65 Z126 65)⟩,⟨(R (R u20 Z1015 20) u24 24),Z4849,(R (R u20 Z1015 20) u24 24),(R (R u20 Z1015 20) u24 24)⟩,⟨Z1815,(R (R (R Z5848 u62 62) u106 106) u126 126),Z1815,Z1815⟩,⟨(R u49 Z2532 49),Z6720,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z297,Z3767,(R Z7563 u64 64),Z297⟩,⟨(R u29 Z1260 29),Z5042,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1956,Z6118,Z1956,Z1956⟩,⟨(R Z2781 u126 126),Z6854,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z4116 u62 62) u126 126),Z7738,(R Z509 u106 106)⟩,⟨Z1407,(R (R Z5429 u62 62) u126 126),Z1407,Z1407⟩,⟨Z2213,Z6386,Z2213,Z2213⟩,⟨(R u60 Z3002 60),(R (R Z7015 u64 64) u104 104),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z722,(R Z4654 u106 106),Z7835,Z722⟩,⟨Z1553,Z5646,Z1553,Z1553⟩,⟨(R u109 Z2325 109),Z6576,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3320,Z7206,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3385,Z7278,(R u65 Z28 65)⟩,⟨(R u16 Z796 16),Z4733,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u88 Z1637 88),(R (R Z5707 u62 62) u126 126),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6624 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3639,Z7516,(R Z188 u84 84)⟩,⟨(R u88 Z1134 88),(R (R Z4892 u62 62) u126 126),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1837,Z5992,Z1837,Z1837⟩,⟨(R u49 Z2591 49),Z6757,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z360,Z3864,Z7620,Z360⟩,⟨Z1335,Z5117,Z1335,Z1335⟩,⟨(R (R u103 Z2027 103) u104 104),Z6182,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2832 103),(R Z6882 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z565,Z4336,(R Z7762 u64 64),Z565⟩,⟨Z1440,Z5502,Z1440,Z1440⟩,⟨Z2243,Z6436,Z2243,Z2243⟩,⟨(R u60 Z3055 60),Z7091,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3471,Z7318,(R u1 Z45 1)⟩,⟨(R Z931 u84 84),Z4759,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1712,(R (R Z5748 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u49 Z2490 49),(R Z6652 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z247,Z3677,Z7533,Z247⟩,⟨(R u88 Z1178 88),(R Z4972 u106 106),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R Z1867 u104 104),(R Z6028 u64 64),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u60 (R u20 Z2648 20) 60),Z6803,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4006,Z7700,(R u65 Z440 65)⟩,⟨Z1359,Z5143,Z1359,Z1359⟩,⟨(R Z2054 u39 39),Z6242,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u88 Z2873 88),Z6950,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z585,Z4518,Z7789,Z585⟩,⟨(R u93 Z1485 93),(R (R (R Z5570 u62 62) u106 106) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2273,Z6514,Z2273,Z2273⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7130,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3531,Z7367,(R u1 Z92 1)⟩,⟨(R u20 Z992 20),Z4826,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1786 u39 39),(R (R Z5788 u62 62) u126 126),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2518 113),(R Z6688 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z284,Z3733,Z7549,Z284⟩,⟨(R u88 Z1241 88),(R Z5014 u106 106),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1934,Z6078,Z1934,Z1934⟩,⟨Z2731,Z6839,Z2731,Z2731⟩⟩,⟨⟨Z483,Z4052,Z7720,Z483⟩,⟨Z1391,(R (R (R Z5176 u62 62) u106 106) u126 126),Z1391,Z1391⟩,⟨Z2160,Z6360,Z2160,Z2160⟩,⟨Z2946,Z6986,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4581 u62 62) u126 126),(R (R Z7816 u64 64) u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1502 29),(R Z5610 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2313 109),Z6552,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3298,Z7164,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,(R Z7394 u64 64),(R u65 Z130 65)⟩,⟨(R u93 Z1077 93),Z4858,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1821,(R (R Z5858 u62 62) u126 126),Z1821,Z1821⟩,⟨(R u113 Z2552 113),Z6725,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3823,Z7582,(R u15 Z308 15)⟩,⟨(R u93 Z1287 93),(R (R Z5052 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1968,Z6130,Z1968,Z1968⟩,⟨(R Z2785 u126 126),(R Z6858 u104 104),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u15 Z519 15),Z4148,(R Z7743 u104 104),(R u15 Z519 15)⟩,⟨Z1411,Z5445,Z1411,Z1411⟩,⟨Z2219,(R Z6400 u64 64),Z2219,Z2219⟩,⟨(R u60 Z3009 60),Z7023,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R (R (R Z4668 u62 62) u106 106) u126 126),(R Z7841 u64 64),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u29 Z1557 29),(R Z5656 u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2330 45),Z6584,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3327,(R Z7240 u104 104),Z3327,Z3327⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36732 ok36732)
