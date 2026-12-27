import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s36154 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 9076861015148939018260) (lf 57349)) (node (lf 101716168335497) (lf 7084306415907579953182) (lf 101716168335497) (lf 101716168335497)) (node (lf 1026930679425286276) (lf 8265006135112823734324) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 828752501791981604) (lf 16040911015) (lf 16040911015))) (node (node (lf 4899282953) (lf 3539321) (lf 1098986069003206724) (lf 4899282953)) (node (lf 4362444841) (lf 7527046293573482151976) (lf 4362444841) (lf 4362444841)) (node (lf 121509793800333) (lf 7896107289032050409536) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438291503) (lf 138001997496390) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5704687637) (lf 963864889196724268) (lf 5704687637) (lf 5704687637)) (node (lf 135801968418983) (lf 9371954888128416448552) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622509769) (lf 1144046255204073556) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986667575) (lf 972867688592605192) (lf 7986667575) (lf 7986667575))) (node (node (lf 319523) (lf 963875879145463872) (lf 319523) (lf 319523)) (node (lf 8389140541) (lf 9372026947921477763116) (lf 8389140541) (lf 8389140541)) (node (lf 193520556802128) (lf 1130531059214909452) (lf 193520556802128) (lf 193520556802128)) (node (lf 3219847) (lf 1098955282677628940) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 3457357) (lf 8560036937906308562980) (lf 1597587)) (node (lf 11611234443) (lf 7527055295275178770462) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453701) (lf 1008905279020630068) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789159081) (lf 1130538757407031332) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1155085) (lf 107213658325027) (lf 134154915053648) (lf 1155085)) (node (lf 16308936883) (lf 9297942731852075089960) (lf 16308936883) (lf 16308936883)) (node (lf 122059348295822) (lf 8855401031261475225664) (lf 122059348295822) (lf 122059348295822)) (node (lf 9372026984762366017710) (lf 130852286480464) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 118208171532435) (lf 95663149309998) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362543159) (lf 7379508371979579588652) (lf 4362543159) (lf 4362543159)) (node (lf 1810587) (lf 1130484879457419272) (lf 1810587) (lf 1810587)) (node (lf 9372058511608756486326) (lf 7305793433487435923464) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 125906229469349) (lf 1144024269602144328) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592287) (lf 8264961095818015064110) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 891797947900542990) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 7231862345302922264590) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 1044953871812460580) (lf 13221568645)) (node (lf 1062944631225090188) (lf 8855256897381701435422) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107668906183) (lf 864791189650931766) (lf 128107668906183) (lf 128107668906183)) (node (lf 68727060930667) (lf 1130534359494672422) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3154370575) (lf 1134993975838007326) (lf 3154370575) (lf 3154370575)) (node (lf 99517816152213) (lf 9297978760649094119464) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309215443) (lf 1135017065582329928) (lf 16309215443) (lf 16309215443)) (node (lf 1990771) (lf 1108013062084804712) (lf 1990771) (lf 1990771))) (node (node (lf 1261038683465875464) (lf 1008905283517022260) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 864792845495992488) (lf 9371765739143089799212) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6241820749) (lf 118756383612936) (lf 6241820749) (lf 6241820749)) (node (lf 14020088513050675216444) (lf 9076861008551869251592) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88859811120685952352403462) (lf 123151745450051) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17114325167) (lf 918829987132964910) (lf 17114325167) (lf 17114325167)) (node (lf 7315693605) (lf 828747553519894548) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 9076626824669780443150) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764917767) (lf 3309929) (lf 118759604486200) (lf 4764917767)) (node (lf 131403384938639) (lf 9371864810638310735902) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772262603) (lf 9371864823832450269238) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091597) (lf 1130538758749208632) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5435924489) (lf 1134999476013858856) (lf 5435924489) (lf 5435924489)) (node (lf 65424767508519) (lf 918826688598081576) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748119) (lf 8265105227498765598796) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852564533) (lf 5534662808028219293704) (lf 7852564533) (lf 7852564533))) (node (node (lf 1288081174635470870) (lf 1008906383028650038) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 2056381) (lf 8855355984270085161004) (lf 2056381) (lf 2056381)) (node (lf 8523603999) (lf 698140415009931276) (lf 8523603999) (lf 8523603999)) (node (lf 17114833121) (lf 738667310071709708) (lf 17114833121) (lf 17114833121))) (node (node (lf 2751782921) (lf 1080987068958376032) (lf 2751782921) (lf 2751782921)) (node (lf 1614019) (lf 9298167915131978907694) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 1130494776001740822) (lf 7449944167) (lf 7449944167)) (node (lf 3408183) (lf 8560117993903508357140) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 9076545764274534137878) (lf 1138821)) (node (lf 128105521160357) (lf 8855193846986918133790) (lf 128105521160357) (lf 128105521160357)) (node (lf 12027736542807803314182) (lf 7527172400960118521908) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908841) (lf 891802896575283236) (lf 1908841) (lf 1908841))) (node (node (lf 109960357789828) (lf 3391869) (lf 1098997069488488516) (lf 109960357789828)) (node (lf 7583834157) (lf 8855211866882985787432) (lf 7583834157) (lf 7583834157)) (node (lf 990904631520952460) (lf 9371846814931498893376) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194343) (lf 1062958374113345606) (lf 16175194343) (lf 16175194343))) (node (node (lf 12080816274) (lf 1080958479508570156) (lf 12080816274) (lf 12080816274)) (node (lf 135801968320663) (lf 6641611587432091074604) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866687688) (lf 9371954913417183887446) (lf 123159866687688) (lf 123159866687688)) (node (lf 140204310421719) (lf 7305658325498614562824) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1368227) (lf 1135012670153392192) (lf 1368227) (lf 1368227)) (node (lf 499757) (lf 7527082325669036064814) (lf 499757) (lf 499757)) (node (lf 15101305049) (lf 1130534357749841932) (lf 15101305049) (lf 15101305049)) (node (lf 3416479) (lf 1071975467966119948) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 9076626836764408348708) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 7084360459103108497438) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453641) (lf 8265105214304626065460) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080992019110232232) (lf 1130511269750145062) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 630797) (lf 810737553727979550) (lf 1099005866923688040) (lf 630797)) (node (lf 8929043885775664726162) (lf 7379508369780556333096) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1071978770662473870) (lf 9298167925027583557696) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856913489) (lf 138005219033168) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118209782210711) (lf 1080959579020197934) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543157) (lf 8264952087519248678956) (lf 4362543157) (lf 4362543157)) (node (lf 1826971) (lf 1130493675550572552) (lf 1826971) (lf 1826971)) (node (lf 7852597305) (lf 8707745983091911983112) (lf 7852597305) (lf 7852597305))) (node (node (lf 8412526040113757855906) (lf 963882481382768716) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8523341879) (lf 7527136368864564609070) (lf 8523341879) (lf 8523341879)) (node (lf 1925315) (lf 138003205963790) (lf 1925315) (lf 1925315)) (node (lf 3391773) (lf 8560027918612425900046) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074183301) (lf 3473761) (lf 9076861023945032040484) (lf 11074183301)) (node (lf 1433647) (lf 7527136360068471586846) (lf 1433647) (lf 1433647)) (node (lf 119310502109321) (lf 9371810780636921724982) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930605) (lf 1130511270958104632) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96217938911367) (lf 819747502097350696) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973625493) (lf 864783493069537320) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 9371909869724328706120) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 1130537662727225452) (lf 16443662515) (lf 16443662515))) (node (node (lf 153935386148872) (lf 1135006073083625524) (lf 153935386148872) (lf 153935386148872)) (node (lf 105565532881064) (lf 7896071249239915102252) (lf 105565532881064) (lf 105565532881064)) (node (lf 761933) (lf 1062934733338279944) (lf 761933) (lf 761933)) (node (lf 16980549853) (lf 972855594232954892) (lf 16980549853) (lf 16980549853))) (node (node (lf 100616656707719) (lf 131954482479188) (lf 100616656707719) (lf 100616656707719)) (node (lf 1441187619047702584) (lf 9298077843139431333934) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906709733) (lf 85222083919892) (lf 15906709733) (lf 15906709733)) (node (lf 3211559) (lf 1044953870336065550) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208302727) (lf 3342701) (lf 1071975470918910008) (lf 11208302727)) (node (lf 1071952929991475342) (lf 1134993975838146590) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1679437) (lf 8265105215404137693238) (lf 1679437) (lf 1679437)) (node (lf 139104127590573) (lf 138001863278660) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1543675923) (lf 878297596391964716) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 9298077839840896450600) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415303) (lf 8855446073854818779212) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664461493) (lf 6789068426640514777096) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12819095703) (lf 1135007172595253302) (lf 12819095703) (lf 12819095703)) (node (lf 2056383) (lf 1008900880974118956) (lf 2056383) (lf 2056383)) (node (lf 1827031) (lf 1130494775330652172) (lf 1827031) (lf 1827031)) (node (lf 17114603713) (lf 9076536751577721241612) (lf 17114603713) (lf 17114603713))) (node (node (lf 57727112241161) (lf 1144037463741677664) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613893) (lf 9372080992216517935150) (lf 1613893) (lf 1613893)) (node (lf 7986864231) (lf 1130512368188047382) (lf 7986864231) (lf 7986864231)) (node (lf 3391803) (lf 9076626827968315326484) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3375433) (lf 118757322784790) (lf 1138823)) (node (lf 1044936279962468516) (lf 6715389548831227346974) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15503794375) (lf 9298059832039456702516) (lf 15503794375) (lf 15503794375)) (node (lf 7047028777) (lf 138003206144036) (lf 7047028777) (lf 7047028777))) (node (node (lf 109962438189188) (lf 3506557) (lf 1062958370958999622) (lf 109962438189188)) (node (lf 925737) (lf 6715398561528040243240) (lf 925737) (lf 925737)) (node (lf 1062970472097415308) (lf 8855355995265201438784) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194287) (lf 1107994370387132486) (lf 16175194287) (lf 16175194287))) (node (node (lf 1237015) (lf 1144021519279570988) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 7527055302971760164908) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778323) (lf 9298240000213807661152) (lf 778323) (lf 778323)) (node (lf 140204310323383) (lf 9002758780282980319240) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88255274414894044227608610) (lf 918844286085726280) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953559213) (lf 8855247898978539700270) (lf 12953559213) (lf 12953559213)) (node (lf 876645) (lf 1130538755796418572) (lf 876645) (lf 876645)) (node (lf 3547567) (lf 6051198666989325418510) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3408215) (lf 972886382169604132) (lf 2483134469)) (node (lf 7315234853) (lf 8264952079822667284510) (lf 7315234853) (lf 7315234853)) (node (lf 57729259970569) (lf 8855446060660679245876) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 137999850012710) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552835717) (lf 86867056287774) (lf 9076861061328427384936) (lf 112711552835717)) (node (lf 64325255864341) (lf 8264952085320225423400) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223437) (lf 918844280784126024) (lf 6510223437) (lf 6510223437)) (node (lf 7584194641) (lf 138004682965102) (lf 7584194641) (lf 7584194641))) (node (node (lf 963870386419851410) (lf 1135014320159031342) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 466997) (lf 7084369473998944649260) (lf 466997) (lf 466997)) (node (lf 2056395) (lf 1130504670667014152) (lf 2056395) (lf 2056395)) (node (lf 1024123) (lf 118756383260680) (lf 1024123) (lf 1024123))) (node (node (lf 1368103) (lf 1080976073842098252) (lf 1368103) (lf 1368103)) (node (lf 12953575607) (lf 8855301942174068244526) (lf 12953575607) (lf 12953575607)) (node (lf 8929278100447367282850) (lf 1071941932995690510) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522845) (lf 9076536752677232869390) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3162467) (lf 891803991053746214) (lf 1105927)) (node (lf 7449468943) (lf 900806792530427934) (lf 7449468943) (lf 7449468943)) (node (lf 972888033719779464) (lf 8265042165009354391606) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 110016824868412175078228012) (lf 138003206307896) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 783713206178758790) (lf 918826688060915747) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 6936804533563976614036) (lf 9298023796645367906344) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308434414017740820) (lf 9298239987019668127816) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9224480056519836713138) (lf 1130538762373087342) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 156134677839884) (lf 1144021519816441908) (lf 156134677839884) (lf 156134677839884)) (node (lf 516147) (lf 9371810775139363586092) (lf 516147) (lf 516147)) (node (lf 16980353229) (lf 1098963530357309448) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902529118) (lf 6789068428839538032652) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6715398561535624495238) (lf 139646433132611) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953559225) (lf 1080959575597416494) (lf 12953559225) (lf 12953559225)) (node (lf 16443613413) (lf 1130531059751780372) (lf 16443613413) (lf 16443613413)) (node (lf 3359023) (lf 675621313334919188) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 3342703) (lf 9076861034940148318264) (lf 13355835527)) (node (lf 3154485289) (lf 9371909846634584522782) (lf 3154485289) (lf 3154485289)) (node (lf 59928820162573) (lf 8855446061760190873654) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007368016167084) (lf 1130531062973005892) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12013723795) (lf 864785697394393132) (lf 12013723795) (lf 12013723795)) (node (lf 93696104703966975552176150) (lf 1134999473396285480) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 118211661586583) (lf 9372026965513663807564) (lf 118211661586583) (lf 118211661586583)) (node (lf 134706416615604) (lf 8707529810309797806088) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 15101075615) (lf 1144014369366499382) (lf 15101075615) (lf 15101075615)) (node (lf 1400987) (lf 8265105209906579554348) (lf 1400987) (lf 1400987)) (node (lf 1826975) (lf 1130511268005314572) (lf 1826975) (lf 1826975)) (node (lf 16175079617) (lf 828739302619283468) (lf 16175079617) (lf 16175079617))) (node (node (lf 57728185999397) (lf 1144046257687216240) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681115943859833552900) (lf 7896026217641687826484) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798631) (lf 1130531059885998102) (lf 7986798631) (lf 7986798631)) (node (lf 3375425) (lf 1044916484390387732) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204363) (lf 3162443) (lf 9076861016248450646038) (lf 1204363)) (node (lf 1044936279962452104) (lf 7895981169550786134046) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15503909063) (lf 8855355988668131672116) (lf 15503909063) (lf 15503909063)) (node (lf 128108608430249) (lf 1130533259848810532) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13624254603) (lf 3408255) (lf 9076861042636729712710) (lf 13624254603)) (node (lf 3691421747) (lf 783718699776720936) (lf 3691421747) (lf 3691421747)) (node (lf 14966907023) (lf 1008911876090396736) (lf 14966907023) (lf 14966907023)) (node (lf 17114718439) (lf 127553751547984) (lf 17114718439) (lf 17114718439))) (node (node (lf 5838921751) (lf 864786790463569966) (lf 5838921751) (lf 5838921751)) (node (lf 3825655861) (lf 8855220876281263800364) (lf 3825655861) (lf 3825655861)) (node (lf 1827037) (lf 698134917183275016) (lf 1827037) (lf 1827037)) (node (lf 1144050111280365750) (lf 972878683709046792) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 99517413531813) (lf 1080973874818842696) (lf 99517413531813) (lf 99517413531813)) (node (lf 16980091053) (lf 7379517380278345973806) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 1130494775464869902) (lf 1990885) (lf 1990885)) (node (lf 3162391) (lf 6789077437138304417806) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 1062939679261327396) (lf 4630814725)) (node (lf 130303739125901) (lf 7379517371482252951582) (lf 130303739125901) (lf 130303739125901)) (node (lf 12101532530700077006856) (lf 9372026952319524274228) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16040943787) (lf 1130531060959739942) (lf 16040943787) (lf 16040943787))) (node (node (lf 112161729912970) (lf 1080953531370700830) (lf 112161729912970) (lf 112161729912970)) (node (lf 93091568025198314593337364) (lf 7084369471799921393704) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7584096337) (lf 9298077857433082495048) (lf 7584096337) (lf 7584096337)) (node (lf 16175194349) (lf 1130533264412213352) (lf 16175194349) (lf 16175194349))) (node (node (lf 1543675913) (lf 864790095440904244) (lf 1543675913) (lf 1543675913)) (node (lf 106115288719541) (lf 7896026213243641315372) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321749) (lf 1130512367248523272) (lf 6510321749) (lf 6510321749)) (node (lf 2056435) (lf 1062968268442927112) (lf 2056435) (lf 2056435))) (node (node (lf 88858040197222780681601030) (lf 117658683621460) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819292335) (lf 8265042160611307880494) (lf 12819292335) (lf 12819292335)) (node (lf 7047258181) (lf 1130485979774369812) (lf 7047258181) (lf 7047258181)) (node (lf 3490079) (lf 7305739393590442262542) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764803079) (lf 3342691) (lf 882806687403638840) (lf 4764803079)) (node (lf 96218744414351) (lf 918821191039942686) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663051) (lf 7896125297933001785398) (lf 1663051) (lf 1663051)) (node (lf 130307900154029) (lf 1071957876786708536) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 122889) (lf 1008898686447255592) (lf 122889) (lf 122889)) (node (lf 9002857884217955877012) (lf 8265042157312772997160) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104422856248672326) (lf 1008918473160163404) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7852679221) (lf 630578719991365640) (lf 7852679221) (lf 7852679221))) (node (node (lf 1279072875734794252) (lf 100066497560630) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1564861) (lf 9371846803936382615596) (lf 1564861) (lf 1564861)) (node (lf 8523620447) (lf 698136016963354636) (lf 8523620447) (lf 8523620447)) (node (lf 115457101795695841518534718) (lf 6125057699778824273932) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8486322024707295297670) (lf 1135024764781297750) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 565315) (lf 8855401021365870575662) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 1107970730417373204) (lf 16443547813) (lf 16443547813)) (node (lf 3391797) (lf 6789149498030877360148) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122313) (lf 3375481) (lf 8560181070686570725444) (lf 1122313)) (node (lf 385065) (lf 9372080983420424912926) (lf 385065) (lf 385065)) (node (lf 100344827939109294114947084) (lf 9372026953419035902006) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007367613317292) (lf 1130534361507938372) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1220629) (lf 918828892922937388) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 9298122875837170237480) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 1144031961552699476) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800691) (lf 972859992011096072) (lf 8523800691) (lf 8523800691))) (node (node (lf 15033958558) (lf 918839882200670272) (lf 15033958558) (lf 15033958558)) (node (lf 1548349) (lf 8855446056262632734764) (lf 1548349) (lf 1548349)) (node (lf 1585320401457348688) (lf 137998105182220) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 139654084690112) (lf 972885281047347212) (lf 139654084690112) (lf 139654084690112))) (node (node (lf 57728185999369) (lf 1144052852273938499) (lf 57728185999369) (lf 57728185999369)) (node (lf 125907840311429) (lf 9371765743541136310324) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638257863) (lf 1107970730551590934) (lf 15638257863) (lf 15638257863)) (node (lf 3522881) (lf 1098997066267262996) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 286727) (lf 3293509) (lf 738672807629848598) (lf 286727)) (node (lf 128105521160359) (lf 7379454321087469649950) (lf 128105521160359) (lf 128105521160359)) (node (lf 1026932878448541828) (lf 8855301945472603127860) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781959) (lf 1130504672546062372) (lf 16577781959) (lf 16577781959))) (node (node (lf 110512261111943) (lf 3187075) (lf 1107993268392165444) (lf 110512261111943)) (node (lf 368681) (lf 774711500521963560) (lf 368681) (lf 368681)) (node (lf 130305886822541) (lf 8265042170506912530496) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503521126143666995246) (lf 138003206422598) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5704687637) (lf 1008900885470511148) (lf 5704687637) (lf 5704687637)) (node (lf 135801968418967) (lf 9298239969427482083368) (lf 135801968418967) (lf 135801968418967)) (node (lf 123159866687688) (lf 1144052852273938516) (lf 123159866687688) (lf 123159866687688)) (node (lf 69826975260727) (lf 8560027915313891016712) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 352291) (lf 1008913531800387648) (lf 352291) (lf 352291)) (node (lf 4094074925) (lf 9372080991117006307372) (lf 4094074925) (lf 4094074925)) (node (lf 15101321433) (lf 1062934733606715404) (lf 15101321433) (lf 15101321433)) (node (lf 3293443) (lf 1107962482066587660) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 9002758795676143108132) (lf 7158066364012550996100)) (node (lf 15772000427) (lf 783713202218582046) (lf 15772000427) (lf 15772000427)) (node (lf 57729259987013) (lf 1080962874132299828) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992019110461640) (lf 828753601303609382) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 106507) (lf 756694358199435294) (lf 135254426697808) (lf 106507)) (node (lf 12282388627) (lf 9371729708147047514152) (lf 12282388627) (lf 12282388627)) (node (lf 130855441318030) (lf 9298122889031309770816) (lf 130855441318030) (lf 130855441318030)) (node (lf 1974385) (lf 138004682096720) (lf 1974385) (lf 1974385))) (node (node (lf 118209782145171) (lf 963865983540813870) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655849) (lf 7527082324569524437036) (lf 3825655849) (lf 3825655849)) (node (lf 1827027) (lf 698140414741495816) (lf 1827027) (lf 1827027)) (node (lf 7986913385) (lf 882780299124572168) (lf 7986913385) (lf 7986913385))) (node (node (lf 99517413499013) (lf 112161125466188) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523358271) (lf 9297978763947629002798) (lf 8523358271) (lf 8523358271)) (node (lf 1892547) (lf 1130512367651176462) (lf 1892547) (lf 1892547)) (node (lf 3490073) (lf 7305649321597894688782) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 1062968270321975332) (lf 10000375941)) (node (lf 1062952877763674252) (lf 9297978755151535980574) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119310502125705) (lf 7896071254737473241142) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129722712141) (lf 1130537658029604902) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 96217938911371) (lf 1135014319085289502) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322573477) (lf 9371765736944066543656) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430134419) (lf 1144024264971288648) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 1130538761970434152) (lf 7986913395) (lf 7986913395))) (node (node (lf 153933104447496) (lf 1008905279020490804) (lf 153933104447496) (lf 153933104447496)) (node (lf 105565532897460) (lf 7379562415175108132908) (lf 105565532897460) (lf 105565532897460)) (node (lf 8389369941) (lf 138003205914632) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050138345532) (lf 6051171644292049518604) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 100617059377319) (lf 123158389325908) (lf 100617059377319) (lf 100617059377319)) (node (lf 17114325151) (lf 7896125293534955274286) (lf 17114325151) (lf 17114325151)) (node (lf 7852564549) (lf 1130504671472320532) (lf 7852564549) (lf 7852564549)) (node (lf 3309861) (lf 972885281181564942) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3178861) (lf 1044936275599687736) (lf 4765048839)) (node (lf 131404458745999) (lf 963857187447930910) (lf 131404458745999) (lf 131404458745999)) (node (lf 13758980235) (lf 1080963973643927606) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091565) (lf 891820488761327684) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 663565) (lf 1135014319756378152) (lf 663565) (lf 663565)) (node (lf 65424767508503) (lf 7896125290236420390952) (lf 65424767508503) (lf 65424767508503)) (node (lf 122610110881991) (lf 8855401037858544992332) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852433461) (lf 6789041405042750504968) (lf 7852433461) (lf 7852433461))) (node (node (lf 1288081174635470862) (lf 1008913531129298998) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1564851) (lf 9298077842039919706156) (lf 1564851) (lf 1564851)) (node (lf 15101321431) (lf 738675560435449868) (lf 15101321431) (lf 15101321431)) (node (lf 17114833089) (lf 972867688861040652) (lf 17114833089) (lf 17114833089))) (node (node (lf 7046766631) (lf 1135030262339436640) (lf 7046766631) (lf 7046766631)) (node (lf 1630403) (lf 9371954891426951331886) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 1130504671606538262) (lf 7986815079) (lf 7986815079)) (node (lf 3424567) (lf 8707691946493453205524) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 828744800177422358) (lf 1204357)) (node (lf 128104447385737) (lf 9297915704756752678942) (lf 128104447385737) (lf 128104447385737)) (node (lf 98531217821732469624815622) (lf 900818887158333492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584161865) (lf 1130512369127571492) (lf 7584161865) (lf 7584161865))) (node (node (lf 900812293645844612) (lf 3416479) (lf 9076861041537218084932) (lf 900812293645844612)) (node (lf 925741) (lf 9297933724652820332584) (lf 925741) (lf 925741)) (node (lf 1062962225558880396) (lf 918839882737614912) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192058031) (lf 1130533262130511942) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 98966046916740) (lf 1135001675037114412) (lf 98966046916740) (lf 98966046916740)) (node (lf 7010591510958326464662) (lf 6715398563727063498796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15034163400) (lf 9298239994716249522262) (lf 15034163400) (lf 15034163400)) (node (lf 140204310421687) (lf 747672310303211528) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1400995) (lf 1135012667535679552) (lf 1400995) (lf 1400995)) (node (lf 8389107757) (lf 810743596075876398) (lf 8389107757) (lf 8389107757)) (node (lf 1843421) (lf 1098963530625744908) (lf 1843421) (lf 1843421)) (node (lf 3449251) (lf 1098997065730392076) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 882795692287361060) (lf 2483101701)) (node (lf 1417261) (lf 7379508364282998194206) (lf 1417261) (lf 1417261)) (node (lf 57729259986953) (lf 8855401024664405458996) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992018976014504) (lf 891803996086911014) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 5167751181) (lf 900806791725080606) (lf 1108013066178445416) (lf 5167751181)) (node (lf 1482805) (lf 7527082322370501181480) (lf 1482805) (lf 1482805)) (node (lf 53331750395977) (lf 9298239982621621616704) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584211049) (lf 138004280311912) (lf 7584211049) (lf 7584211049))) (node (node (lf 118209782145159) (lf 1080959575597277230) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543157) (lf 8855247897879028072492) (lf 4362543157) (lf 4362543157)) (node (lf 1728715) (lf 747682759421771784) (lf 1728715) (lf 1728715)) (node (lf 206716105818168) (lf 891787498379329544) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 8412490009117514285188) (lf 963882476215304259) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228243487) (lf 864786791604420654) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 1044920335231418382) (lf 1925283) (lf 1925283)) (node (lf 3440925) (lf 8707601871202370748430) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221666949) (lf 3490145) (lf 828753596270444582) (lf 13221666949)) (node (lf 3154468903) (lf 864777995511398430) (lf 3154468903) (lf 3154468903)) (node (lf 128106595131529) (lf 7527172402059630149686) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722466349) (lf 1130512370469748792) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671480967) (lf 864783498371137576) (lf 10671480967) (lf 10671480967)) (node (lf 134702591025317) (lf 7896071247040891846696) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262509879364) (lf 8855446071655795523656) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577880275) (lf 1108015261108060268) (lf 16577880275) (lf 16577880275))) (node (node (lf 1302683) (lf 1135006070465912884) (lf 1302683) (lf 1302683)) (node (lf 516157) (lf 8265006130714777223212) (lf 516157) (lf 516157)) (node (lf 1024093) (lf 1130533257969762312) (lf 1024093) (lf 1024093)) (node (lf 16980484317) (lf 9076437672385918910476) (lf 16980484317) (lf 16980484317))) (node (node (lf 127005875314855) (lf 138549404860500) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953575609) (lf 9371864819434403758126) (lf 12953575609) (lf 12953575609)) (node (lf 16443580645) (lf 137998642053140) (lf 16443580645) (lf 16443580645)) (node (lf 3227943) (lf 1071975468100337678) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355786375) (lf 3162479) (lf 1098997068683182136) (lf 13355786375)) (node (lf 1071961176664260750) (lf 1144001175227105310) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 42336231399437) (lf 8855401025763917086774) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307497500845) (lf 118760410406980) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10134659219) (lf 810742501865848876) (lf 10134659219) (lf 10134659219)) (node (lf 93694038668630720082395158) (lf 9371864816135868874792) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441649815) (lf 9298167931624653324364) (lf 119311441649815) (lf 119311441649815)) (node (lf 138554908754148) (lf 666607517010395144) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14966579351) (lf 1135007169977540662) (lf 14966579351) (lf 14966579351)) (node (lf 1466539) (lf 1080958476085788716) (lf 1466539) (lf 1466539)) (node (lf 17114587351) (lf 828747552983023628) (lf 17114587351) (lf 17114587351)) (node (lf 16980517089) (lf 972868788372684812) (lf 16980517089) (lf 16980517089))) (node (node (lf 3825541157) (lf 1135039058432458864) (lf 3825541157) (lf 3825541157)) (node (lf 46734412161093) (lf 7084369478396991160372) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927751) (lf 85222218137622) (lf 7449927751) (lf 7449927751)) (node (lf 3506491) (lf 882786896194338836) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204359) (lf 3408201) (lf 1062931982679932950) (lf 1204359)) (node (lf 1044928033423917192) (lf 7379472335485979164702) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13490512007) (lf 9371846808334429126708) (lf 13490512007) (lf 13490512007)) (node (lf 108807456308923179341512744) (lf 1044925283906158628) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9814001136676590682123) (lf 3539325) (lf 1044953874094161990) (lf 9814001136676590682123)) (node (lf 925761) (lf 7084333443002902364200) (lf 925761) (lf 925761)) (node (lf 16040681671) (lf 9298077853035035983936) (lf 16040681671) (lf 16040681671)) (node (lf 17114718443) (lf 1130538759688732742) (lf 17114718443) (lf 17114718443))) (node (node (lf 3691175955) (lf 810743601377476654) (lf 3691175955) (lf 3691175955)) (node (lf 9076653869361651826838) (lf 783720898799976492) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778315) (lf 9372026976508780085344) (lf 778315) (lf 778315)) (node (lf 140204310192311) (lf 7231952413996934955016) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88255274378863047984037892) (lf 109956800512067) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980123837) (lf 9297969756748374245422) (lf 16980123837) (lf 16980123837)) (node (lf 106994141370981130044981282) (lf 1130485979371716622) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3383707) (lf 6789068429939049660430) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 8560181053094384680996) (lf 4630618117)) (node (lf 7315234829) (lf 8855247890182446678046) (lf 7315234829) (lf 7315234829)) (node (lf 57729796874249) (lf 9298167918430513791028) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 118758397141030) (lf 15906726091) (lf 15906726091))) (node (node (lf 94567463469188) (lf 107212987596830) (lf 9076870070726705397868) (lf 94567463469188)) (node (lf 64324987297813) (lf 8855247895680004816936) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965261) (lf 7896125307828606435400) (lf 7583965261) (lf 7583965261)) (node (lf 7584161873) (lf 138005085618292) (lf 7584161873) (lf 7584161873))) (node (node (lf 963870385950048390) (lf 1144009973803499566) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362543145) (lf 7379517379178834346028) (lf 4362543145) (lf 4362543145)) (node (lf 1663131) (lf 882790748243132424) (lf 1663131) (lf 1663131)) (node (lf 1040507) (lf 1044909887320621064) (lf 1040507) (lf 1040507))) (node (node (lf 30239724216359) (lf 1135019264605519939) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575599) (lf 9298023799943902789678) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 1130534357884059662) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 6789149494732342476814) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1006706695) (lf 3195235) (lf 118758396526630) (lf 1006706695)) (node (lf 61026049810471) (lf 8265042151815214858270) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044945627757707400) (lf 8855337975369133785142) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057873101) (lf 1044936279022436408) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1006739465) (lf 918841537642201128) (lf 1006739465) (lf 1006739465)) (node (lf 9002857885867424759972) (lf 9371810772940340330536) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262509764628) (lf 9372026963314640552008) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2007157) (lf 1130538762775740532) (lf 2007157) (lf 2007157))) (node (node (lf 156136825323532) (lf 864791194952532022) (lf 156136825323532) (lf 156136825323532)) (node (lf 1007679) (lf 7527172396562072010796) (lf 1007679) (lf 1007679)) (node (lf 138553499295948) (lf 1130537656016338952) (lf 138553499295948) (lf 138553499295948)) (node (lf 14093884496544902529086) (lf 666609716033650700) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8486322024707362447522) (lf 139651063988308) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953559225) (lf 1135002771931168814) (lf 12953559225) (lf 12953559225)) (node (lf 15906676933) (lf 1130533258775068692) (lf 15906676933) (lf 15906676933)) (node (lf 3211569) (lf 972859992816402452) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208417415) (lf 3457393) (lf 9076870042139403075640) (lf 11208417415)) (node (lf 4362461229) (lf 8855446048566051340318) (lf 4362461229) (lf 4362461229)) (node (lf 59928551661581) (lf 9298167919530025418806) (lf 59928551661581) (lf 59928551661581)) (node (lf 8855504637150434525356) (lf 1062957274601717828) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161207443) (lf 864785690951942188) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 1144006672785244200) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116066455) (lf 9372081008709192351820) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513980596) (lf 6124994647185017716744) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1573022) (lf 1144021519950659638) (lf 1573022) (lf 1573022)) (node (lf 2056363) (lf 8855401020266358947884) (lf 2056363) (lf 2056363)) (node (lf 17114587295) (lf 891797947766325260) (lf 17114587295) (lf 17114587295)) (node (lf 139654890127584) (lf 972878683977482252) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 3825541129) (lf 1144046255204073539) (lf 3825541129) (lf 3825541129)) (node (lf 125907840344261) (lf 8264961099116549947444) (lf 125907840344261) (lf 125907840344261)) (node (lf 6912794663) (lf 1130533258909286422) (lf 6912794663) (lf 6912794663)) (node (lf 3408193) (lf 1062930883168305172) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335435) (lf 3293515) (lf 6789149506826970382372) (lf 1335435)) (node (lf 1400875) (lf 8264916051025648255006) (lf 1400875) (lf 1400875)) (node (lf 14430036103) (lf 9298077846437966217268) (lf 14430036103) (lf 14430036103)) (node (lf 132506789388489) (lf 1071946881670430756) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476787339) (lf 3441023) (lf 127557845188688) (lf 11476787339)) (node (lf 3557187603) (lf 7895990182247599030312) (lf 3557187603) (lf 3557187603)) (node (lf 16040648847) (lf 1080969471202066496) (lf 16040648847) (lf 16040648847)) (node (lf 140203773452463) (lf 138004279394384) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47832447049751) (lf 878307492130979886) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655861) (lf 9297942734051098345516) (lf 3825655861) (lf 3825655861)) (node (lf 1810643) (lf 1130480481410842632) (lf 1810643) (lf 1810643)) (node (lf 1144050111280234678) (lf 8560117987306438590472) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 95119098552453) (lf 1135017065582231619) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564735) (lf 7527091332868290822190) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 1130504671069667342) (lf 1876163) (lf 1876163)) (node (lf 3277079) (lf 972859992413749262) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 1071946878650286116) (lf 9463472261)) (node (lf 130303739076749) (lf 7527091324072197799966) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502125765) (lf 9372080995515052818484) (lf 119310502125765) (lf 119310502125765)) (node (lf 15772246187) (lf 1062940781927301158) (lf 15772246187) (lf 15772246187))) (node (node (lf 918828891447050372) (lf 1080950779504255006) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593222676) (lf 7527091329569755938856) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728595) (lf 9371864833728054919240) (lf 1728595) (lf 1728595)) (node (lf 16175194345) (lf 1071984265065775208) (lf 16175194345) (lf 16175194345))) (node (node (lf 3825393685) (lf 98966985932852) (lf 3825393685) (lf 3825393685)) (node (lf 101717107974313) (lf 8264961094718503436332) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510321741) (lf 85221278613512) (lf 6510321741) (lf 6510321741)) (node (lf 2056427) (lf 1071975467697684488) (lf 2056427) (lf 2056427))) (node (node (lf 88859811120685952419553314) (lf 117653516222531) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12819292319) (lf 8855337970971087274030) (lf 12819292319) (lf 12819292319)) (node (lf 7047258149) (lf 1130493676355878932) (lf 7047258149) (lf 7047258149)) (node (lf 3522847) (lf 828740402130911246) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617368583) (lf 3178857) (lf 972885284000137272) (lf 2617368583)) (node (lf 131403384971431) (lf 7896125284738862252062) (lf 131403384971431) (lf 131403384971431)) (node (lf 7181279307) (lf 8265060179407863906358) (lf 7181279307) (lf 7181279307)) (node (lf 139104396091621) (lf 1130534360702631992) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5435940873) (lf 1008913530189774888) (lf 5435940873) (lf 5435940873)) (node (lf 9002857885867424645268) (lf 8855337967672552390696) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12617996332616565440534) (lf 1080976068271833164) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 68727329415253) (lf 972854494452875272) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1302559) (lf 100061195821110) (lf 1302559) (lf 1302559)) (node (lf 1548467) (lf 918828887621337132) (lf 1548467) (lf 1548467)) (node (lf 6510338079) (lf 698139315498287116) (lf 6510338079) (lf 6510338079)) (node (lf 17114783983) (lf 6789140486433576091660) (lf 17114783983) (lf 17114783983))) (node (node (lf 1384489) (lf 1135024762163740739) (lf 1384489) (lf 1384489)) (node (lf 581699) (lf 9298122879135705120814) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 1130538756333289492) (lf 15369543845) (lf 15369543845)) (node (lf 3424565) (lf 7305739396888977145876) (lf 3424565) (lf 3424565)))) (node (node (node (lf 73735) (lf 3408249) (lf 118760409792580) (lf 73735)) (node (lf 7583686697) (lf 6420241649148895789096) (lf 7583686697) (lf 7583686697)) (node (lf 130305886871749) (lf 9372080996614564446262) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 1130537660042870852) (lf 1957999) (lf 1957999))) (node (node (lf 172051) (lf 918841537910636588) (lf 172051) (lf 172051)) (node (lf 135802102669479) (lf 9371909852132142661672) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076770979996205891734) (lf 1080987063388209236) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800679) (lf 8707538817509052563464) (lf 8523800679) (lf 8523800679))) (node (node (lf 15033958558) (lf 918841539252813888) (lf 15033958558) (lf 15033958558)) (node (lf 4362575925) (lf 9298167914032467279916) (lf 4362575925) (lf 4362575925)) (node (lf 193520556818524) (lf 118757658820620) (lf 193520556818524) (lf 193520556818524)) (node (lf 138554573062336) (lf 118756651696140) (lf 138554573062336) (lf 138554573062336))) (node (node (lf 101716168335525) (lf 1144052856904466556) (lf 101716168335525) (lf 101716168335525)) (node (lf 1026932878649893058) (lf 7379562419573154644020) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638257831) (lf 1130538756467507222) (lf 15638257831) (lf 15638257831)) (node (lf 3547567) (lf 1108004265522020372) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 9076536757075279380502) (lf 77978150488493595035746308)) (node (lf 128104447402121) (lf 756691604454309918) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630279) (lf 9298023803242437673012) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 882795697320525860) (lf 16577781927) (lf 16577781927))) (node (node (lf 110512261111941) (lf 3219847) (lf 1044953873959944260) (lf 110512261111941)) (node (lf 7583670313) (lf 7895981175048344272936) (lf 7583670313) (lf 7583670313)) (node (lf 130306960629901) (lf 8855337980866691924032) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194347) (lf 1044943975603830854) (lf 16175194347) (lf 16175194347))) (node (node (lf 98966046916740) (lf 1008913530458210348) (lf 98966046916740) (lf 98966046916740)) (node (lf 105015642742935) (lf 9372026945722454507560) (lf 105015642742935) (lf 105015642742935)) (node (lf 15034163414) (lf 8855446079352376918102) (lf 15034163414) (lf 15034163414)) (node (lf 65428660084791) (lf 9002749773083725561864) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 417827) (lf 1080969474624847936) (lf 417827) (lf 417827)) (node (lf 499765) (lf 7084360467899201519662) (lf 499765) (lf 499765)) (node (lf 1843423) (lf 1130533258238197772) (lf 1843423) (lf 1843423)) (node (lf 3326211) (lf 1044953870201847820) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3162451) (lf 828752496758816804) (lf 1089541)) (node (lf 11745452171) (lf 8264925058224903012382) (lf 11745452171) (lf 11745452171)) (node (lf 40136939708425) (lf 1135006070466052148) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992019110461608) (lf 1130504672680280102) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 106501) (lf 774708756708950046) (lf 1108015258624950352) (lf 106501)) (node (lf 16308953267) (lf 6715425583125804515368) (lf 16308953267) (lf 16308953267)) (node (lf 130856783528078) (lf 9371909865326282195008) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129856946257) (lf 138005084799056) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 100615985488007) (lf 1008901984982138926) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825655849) (lf 810742496564248620) (lf 3825655849) (lf 3825655849)) (node (lf 1827019) (lf 1130485978969063432) (lf 1827019) (lf 1827019)) (node (lf 7986913337) (lf 972885280778911752) (lf 7986913337) (lf 7986913337))) (node (node (lf 125906229502117) (lf 112155823800387) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309039) (lf 9371765740242601426990) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 85221681266702) (lf 1892515) (lf 1892515)) (node (lf 3522841) (lf 738668409583337486) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074117765) (lf 3408225) (lf 1071975469576732708) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 9371765731446508404766) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147913) (lf 8855301946572114755638) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792478797) (lf 1130538757541249062) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10671480971) (lf 774711505823563816) (lf 10671480971) (lf 10671480971)) (node (lf 134702322573461) (lf 7379562412976084877352) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309182611) (lf 8265105225299742343240) (lf 16309182611) (lf 16309182611)) (node (lf 16577896691) (lf 1071986464089030764) (lf 16577896691) (lf 16577896691))) (node (node (lf 153935386165268) (lf 1008913530995081268) (lf 153935386165268) (lf 153935386165268)) (node (lf 101717040857256) (lf 7527136367765052981292) (lf 101717040857256) (lf 101717040857256)) (node (lf 761941) (lf 1044920334828765192) (lf 761941) (lf 761941)) (node (lf 114852565098911132447113276) (lf 6789041407241773760524) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 96218610196615) (lf 131952334995540) (lf 96218610196615) (lf 96218610196615)) (node (lf 1581121) (lf 8265060175009817395246) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 882790749048438804) (lf 7852564517) (lf 7852564517)) (node (lf 3326245) (lf 118756785913870) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597689991) (lf 3244397) (lf 1107986671322398776) (lf 9597689991)) (node (lf 855780147877691534) (lf 1008893184392724510) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1925323) (lf 1135007169977679926) (lf 1925323) (lf 1925323)) (node (lf 132507057627309) (lf 1130512371275055172) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 663561) (lf 1144006675268616232) (lf 663561) (lf 663561)) (node (lf 30239992635415) (lf 8265060171711282511912) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653084887) (lf 9298122895628379537484) (lf 135804653084887) (lf 135804653084887)) (node (lf 68727329169461) (lf 639585919246123016) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10551960982613777367054) (lf 1080963977066709046) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1564843) (lf 9371864818334892130348) (lf 1564843) (lf 1564843)) (node (lf 1843423) (lf 1130493675819008012) (lf 1843423) (lf 1843423)) (node (lf 17114734817) (lf 8560027917512914272268) (lf 17114734817) (lf 17114734817))) (node (node (lf 31338833174537) (lf 1135030264486920288) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663171) (lf 9298239972726016966702) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 882790749182656534) (lf 7047274567) (lf 7047274567)) (node (lf 3506487) (lf 8781478922788425629716) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 972878684648570902) (lf 1335429)) (node (lf 128105521160329) (lf 9371702681051725103134) (lf 128105521160329) (lf 128105521160329)) (node (lf 12027736550504384708614) (lf 8265042163909842763828) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584161833) (lf 90170356006948) (lf 7584161833) (lf 7584161833))) (node (node (lf 900812293645844612) (lf 3441021) (lf 118760544010310) (lf 900812293645844612)) (node (lf 532521) (lf 9371720700947792756776) (lf 532521) (lf 532521)) (node (lf 1062970472097464460) (lf 7896125303430559924288) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114734831) (lf 1130534361642156102) (lf 17114734831) (lf 17114734831))) (node (node (lf 98966046916740) (lf 1135014320024813612) (lf 98966046916740) (lf 98966046916740)) (node (lf 9076653869361651925158) (lf 7084333445201925619756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778333) (lf 9372026971011221946454) (lf 778333) (lf 778333)) (node (lf 135805995245751) (lf 972868788104249352) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1466531) (lf 1144019866924638272) (lf 1466531) (lf 1466531)) (node (lf 1024061) (lf 7896017207143898185774) (lf 1024061) (lf 1024061)) (node (lf 1843417) (lf 1130537656284774412) (lf 1843417) (lf 1843417)) (node (lf 3482023) (lf 1108004264985149452) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 3539285) (lf 972885282657959972) (lf 4630585349)) (node (lf 3020251173) (lf 7527082316872943042590) (lf 3020251173) (lf 3020251173)) (node (lf 57729796874309) (lf 9298122882434240004148) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925227) (lf 1130512369261789222) (lf 1925227) (lf 1925227))) (node (node (lf 5167751181) (lf 918841536971112478) (lf 1108015265201700972) (lf 5167751181)) (node (lf 31339638464533) (lf 810740297540993064) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436448841) (lf 9372026958916594040896) (lf 5436448841) (lf 5436448841)) (node (lf 62129722695761) (lf 138004548747372) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 819742003734659206) (lf 1080971124630487086) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3825639465) (lf 9297969755648862617644) (lf 3825639465) (lf 3825639465)) (node (lf 2056403) (lf 1130494775062216712) (lf 2056403) (lf 2056403)) (node (lf 206716105719864) (lf 972886380290555912) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 8412526037914533249156) (lf 1008918477656555596) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341871) (lf 7896071250339426730030) (lf 8523341871) (lf 8523341871)) (node (lf 1990851) (lf 1130531059349127182) (lf 1990851) (lf 1990851)) (node (lf 3473693) (lf 8781388847497343172622) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 8560118003799113007142) (lf 13221798021)) (node (lf 3154436111) (lf 8855301933377975222302) (lf 3154436111) (lf 3154436111)) (node (lf 128107668906121) (lf 900819986669961270) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792233005) (lf 101165472284728) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745222791) (lf 900812289282998307) (lf 11745222791) (lf 11745222791)) (node (lf 134702591025301) (lf 8265006128515753967656) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544200348022960848916) (lf 9298167929425630068808) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577880243) (lf 1130538762238869612) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269907) (lf 1144013272338382900) (lf 1269907) (lf 1269907)) (node (lf 499763) (lf 8855301941074556616748) (lf 499763) (lf 499763)) (node (lf 15101305037) (lf 1071941932593037320) (lf 15101305037) (lf 15101305037)) (node (lf 9335178535360133824700) (lf 6051198665889813790732) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 100617059360903) (lf 138546787287107) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575609) (lf 963865983540953134) (lf 12953575609) (lf 12953575609)) (node (lf 15638241477) (lf 138003206012948) (lf 15638241477) (lf 15638241477)) (node (lf 3309863) (lf 1108004265119367182) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10134610055) (lf 3244399) (lf 1108004267937939512) (lf 10134610055)) (node (lf 1071961176664227982) (lf 8855401012569777553438) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59928820162629) (lf 9298122883533751631926) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127393965) (lf 138003206406212) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12013707411) (lf 810742495423397932) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 1008898681950863400) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415255) (lf 9371954907919625748556) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135041812513980596) (lf 972858892499451912) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12819095695) (lf 1135014320695902262) (lf 12819095695) (lf 12819095695)) (node (lf 1466523) (lf 1135001672419541036) (lf 1466523) (lf 1466523)) (node (lf 14967038111) (lf 1130504670935449612) (lf 14967038111) (lf 14967038111)) (node (lf 16980517057) (lf 7231952416195958210572) (lf 16980517057) (lf 16980517057))) (node (node (lf 2751766537) (lf 1135039055815114819) (lf 2751766537) (lf 2751766537)) (node (lf 97926681079912863791333380) (lf 7379517383576880857140) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 138003206029334) (lf 7449927719) (lf 7449927719)) (node (lf 3522875) (lf 972885281584218132) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335431) (lf 3424585) (lf 1108004265656238102) (lf 1335431)) (node (lf 8560118005452542083208) (lf 7527046288075924013086) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 127008023060679) (lf 7896125296833490157620) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404873) (lf 1130531060825522212) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9597722763) (lf 3359103) (lf 1062968272603676742) (lf 9597722763)) (node (lf 11216124835161132335144) (lf 7379481348182792060968) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 13624729743) (lf 9371864829330008408128) (lf 13624729743) (lf 13624729743)) (node (lf 140203773485231) (lf 14496784464) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3691241495) (lf 819750800632234030) (lf 3691241495) (lf 3691241495)) (node (lf 9076653868811560468630) (lf 7895990184446622285868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 9372081019704308629600) (lf 680011) (lf 680011)) (node (lf 135805189939383) (lf 7305739390291907379208) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88255274414891845003001860) (lf 963880284506996808) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685058221) (lf 9371756733043346669614) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 738675560569667598) (lf 1892581) (lf 1892581)) (node (lf 3490059) (lf 972858892902105102) (lf 3490059) (lf 3490059)))) (node (node (node (lf 2483200005) (lf 3490135) (lf 118758262308900) (lf 2483200005)) (node (lf 59926403915789) (lf 9297969747952281223198) (lf 59926403915789) (lf 59926403915789)) (node (lf 12101424440460528091144) (lf 9371954894725486215220) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15906726059) (lf 138003206160422) (lf 15906726059) (lf 15906726059))) (node (node (lf 112159649513604) (lf 1008895937332641822) (lf 9076897092324469669996) (lf 112159649513604)) (node (lf 93089501971846011145191444) (lf 9297969753449839362088) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223433) (lf 8265060189303468556360) (lf 6510223433) (lf 6510223433)) (node (lf 13577312605488510992464) (lf 138005219836022) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 963870386419851398) (lf 1144021519413788718) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 532537) (lf 7527091331768779194412) (lf 532537) (lf 532537)) (node (lf 9224371956932425629850) (lf 1130511267736879112) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072827) (lf 1062924286098538504) (lf 2072827) (lf 2072827))) (node (node (lf 30239724199943) (lf 1135019269370642508) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953575583) (lf 9371810776238875213870) (lf 12953575583) (lf 12953575583)) (node (lf 7315726437) (lf 1130537656418992142) (lf 7315726437) (lf 7315726437)) (node (lf 3408159) (lf 972868788506902542) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1543577607) (lf 3228003) (lf 1071975469710950438) (lf 1543577607)) (node (lf 61026049777679) (lf 8855337962174994251806) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044953874296258696) (lf 9298059833138968330294) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132507057873069) (lf 1130531062167699512) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 122893) (lf 92364614426664) (lf 122893) (lf 122893)) (node (lf 9002857885867424759956) (lf 7527172394363048755240) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 9372081006510169096264) (lf 1761367) (lf 1761367)) (node (lf 8389566579) (lf 5239505895649074839560) (lf 8389566579) (lf 8389566579))) (node (node (lf 156136825651220) (lf 864791188510081078) (lf 156136825651220) (lf 156136825651220)) (node (lf 417835) (lf 8855337969871575646252) (lf 417835) (lf 417835)) (node (lf 1826911) (lf 1107970729612066824) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902398014) (lf 972858892767887372) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8486285992611741450374) (lf 1080981569252753494) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1581245) (lf 1144009971320127534) (lf 1581245) (lf 1581245)) (node (lf 15906676901) (lf 1071941933398343700) (lf 15906676901) (lf 15906676901)) (node (lf 3244337) (lf 8707538824106122330132) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355901063) (lf 3482023) (lf 891820483728162884) (lf 13355901063)) (node (lf 385069) (lf 9298167906335885885470) (lf 385069) (lf 385069)) (node (lf 100344827939109294114947140) (lf 9371954895824997842998) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298240007368015970476) (lf 1130533261996294212) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14161436819) (lf 900814488306475052) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957927) (lf 8265105207707556298792) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571270) (lf 1008923970718318676) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 138554908639412) (lf 7305586267904576503816) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1835166) (lf 900825483422752832) (lf 1835166) (lf 1835166)) (node (lf 2056347) (lf 9298122878036193493036) (lf 2056347) (lf 2056347)) (node (lf 1843297) (lf 1130512367516958732) (lf 1843297) (lf 1843297)) (node (lf 139654890127552) (lf 8560117989505461846028) (lf 139654890127552) (lf 139654890127552))) (node (node (lf 7046897705) (lf 1144046259834699888) (lf 7046897705) (lf 7046897705)) (node (lf 112713432342661) (lf 8855256909476329340980) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040927463) (lf 1130534358420930582) (lf 16040927463) (lf 16040927463)) (node (lf 3440961) (lf 1098959680724140052) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597579) (lf 3391821) (lf 747687703466000420) (lf 1597579)) (node (lf 3154485291) (lf 9297933719155262193694) (lf 3154485291) (lf 3154485291)) (node (lf 8486466154191170060422) (lf 9371864822732938641460) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789388457) (lf 1130534359360454692) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13624270987) (lf 3506559) (lf 129756868477008) (lf 13624270987)) (node (lf 12282405043) (lf 8264925063722461151272) (lf 12282405043) (lf 12282405043)) (node (lf 16040845455) (lf 1135012667535818816) (lf 16040845455) (lf 16040845455)) (node (lf 16040911023) (lf 129752774836304) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517546408279781031942) (lf 900827139535339566) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35737953558569) (lf 9371729710346070769708) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810635) (lf 698136016694919176) (lf 1810635) (lf 1810635)) (node (lf 1112522164304265398) (lf 8707691939896383438856) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 125905692598437) (lf 1135017070347386952) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592311) (lf 819750795330633774) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 882790748645785614) (lf 1876131) (lf 1876131)) (node (lf 3375385) (lf 6125057700878335901710) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000343173) (lf 3440987) (lf 1098968476817162276) (lf 10000343173)) (node (lf 846771849111306380) (lf 819741999237611550) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128106595147973) (lf 7379562420672666271798) (lf 128106595147973) (lf 128106595147973)) (node (lf 9224444023324234301610) (lf 1130533259983028262) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112161729912964) (lf 1080971123556745246) (lf 112161729912964) (lf 112161729912964)) (node (lf 101716973740197) (lf 819747496795750440) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 1008916274136907848) (lf 5839167571) (lf 5839167571)) (node (lf 16175177961) (lf 1130534363923857512) (lf 16175177961) (lf 16175177961))) (node (node (lf 3825393673) (lf 98961684193332) (lf 3825393673) (lf 3825393673)) (node (lf 106115288719529) (lf 8855256905078282829868) (lf 106115288719529) (lf 106115288719529)) (node (lf 8389402717) (lf 137997836746760) (lf 8389402717) (lf 8389402717)) (node (lf 2072701) (lf 1108004264716713992) (lf 2072701) (lf 2072701))) (node (node (lf 88859811084653856798556166) (lf 117660831105108) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17114325175) (lf 9298059828740921819182) (lf 17114325175) (lf 17114325175)) (node (lf 7852630117) (lf 747682760227078164) (lf 7852630117) (lf 7852630117)) (node (lf 3178789) (lf 972878684111699982) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764852231) (lf 3211625) (lf 972886383511781432) (lf 4764852231)) (node (lf 131403384971407) (lf 8855355976573503766558) (lf 131403384971407) (lf 131403384971407)) (node (lf 12175328511995280900106) (lf 8855355989767643299894) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132507057823949) (lf 1130537659237564472) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 663567) (lf 1080956280485314600) (lf 663567) (lf 663567)) (node (lf 1499191) (lf 9298059825442386935848) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672278) (lf 1135019264605585484) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389566549) (lf 8559919828922833928200) (lf 8389566549) (lf 8389566549))) (node (node (lf 1288063580368977934) (lf 963870386754863158) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1548459) (lf 7896125292435443646508) (lf 1548459) (lf 1548459)) (node (lf 8523604055) (lf 666609718919331852) (lf 8523604055) (lf 8523604055)) (node (lf 9408965512754617893054) (lf 7231862344203410636812) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2751782949) (lf 1144031961552699459) (lf 2751782949) (lf 2751782949)) (node (lf 614467) (lf 9371909855430677545006) (lf 614467) (lf 614467)) (node (lf 9003074085041038983332) (lf 738675561106538518) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522869) (lf 828743700665794580) (lf 3522869) (lf 3522869)))) (node (node (node (lf 335881) (lf 3424633) (lf 1044942872669454404) (lf 335881)) (node (lf 532527) (lf 7084324435803647606824) (lf 532527) (lf 532527)) (node (lf 112713566560397) (lf 7527172407557188288576) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574767) (lf 1130538759554515012) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 434197) (lf 94568939421740) (lf 434197) (lf 434197)) (node (lf 135802102669463) (lf 8855446054063609479208) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061472918) (lf 1135030259721961556) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800663) (lf 6789140484234552836104) (lf 8523800663) (lf 8523800663))) (node (node (lf 1835200) (lf 105564055699520) (lf 1835200) (lf 1835200)) (node (lf 4362575917) (lf 9371954890327439704108) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348688) (lf 138003205947404) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3187075) (lf 1044912086343876620) (lf 3187075) (lf 3187075))) (node (node (lf 92919941079177) (lf 6641584558137745408030) (lf 92919941079177) (lf 92919941079177)) (node (lf 918844288368394372) (lf 7527136372163099492404) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16577847527) (lf 747687708499165220) (lf 16577847527) (lf 16577847527)) (node (lf 3178821) (lf 8707908119275567382548) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 1106053) (lf 3162439) (lf 7305658333195195957270) (lf 1106053)) (node (lf 101716168319113) (lf 8264898036627138740254) (lf 101716168319113) (lf 101716168319113)) (node (lf 12027736550504451858498) (lf 9371810779537410097204) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15503777959) (lf 1130511269615927332) (lf 15503777959) (lf 15503777959))) (node (node (lf 92368171745412) (lf 3375485) (lf 1062968272469459012) (lf 92368171745412)) (node (lf 532525) (lf 8264916056523206393896) (lf 532525) (lf 532525)) (node (lf 1062970472097464516) (lf 9298059838636526469184) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507192090799) (lf 1130531063107223622) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10000416900) (lf 1080958476085461027) (lf 10000416900) (lf 10000416900)) (node (lf 135802505322663) (lf 9372080988917983051816) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564376776) (lf 9298167937122211463254) (lf 14564376776) (lf 14564376776)) (node (lf 69826975031351) (lf 6789149491433807593480) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1351843) (lf 1080969471201927232) (lf 1351843) (lf 1351843)) (node (lf 8389107765) (lf 7379508373079091216430) (lf 8389107765) (lf 8389107765)) (node (lf 15101305049) (lf 1071941932861472780) (lf 15101305049) (lf 15101305049)) (node (lf 3350935) (lf 1062968268711362572) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3375445) (lf 8560118002699601379364) (lf 872488965)) (node (lf 15772016811) (lf 6715425577628246376478) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874311) (lf 1144013269855010868) (lf 57729796874311) (lf 57729796874311)) (node (lf 1049465172316979368) (lf 882796796832153638) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 368653) (lf 783715955963707422) (lf 1062977069904658536) (lf 368653)) (node (lf 16308920467) (lf 7084360464600666636328) (lf 16308920467) (lf 16308920467)) (node (lf 130856783495310) (lf 8855446067257749012544) (lf 130856783495310) (lf 130856783495310)) (node (lf 7584211053) (lf 135250333057104) (lf 7584211053) (lf 7584211053))) (node (node (lf 118208171532423) (lf 1008913530592428078) (lf 118208171532423) (lf 118208171532423)) (node (lf 466999) (lf 7896017206044386557996) (lf 466999) (lf 466999)) (node (lf 2056415) (lf 738675560167014408) (lf 2056415) (lf 2056415)) (node (lf 7986815033) (lf 8560172030501967134728) (lf 7986815033) (lf 7986815033))) (node (node (lf 6641602578041397330052) (lf 112163272949836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228309023) (lf 7379562416274619760686) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 137998239399950) (lf 1990891) (lf 1990891)) (node (lf 3375389) (lf 972867688995258382) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221601413) (lf 3440993) (lf 1108004266595762212) (lf 13221601413)) (node (lf 1062952877763625100) (lf 7379562407478526738462) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128107668906181) (lf 9298023804341949300790) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930637) (lf 882806692436803640) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11745222795) (lf 783718705078321192) (lf 11745222795) (lf 11745222795)) (node (lf 103916265447573) (lf 7527136365566029725736) (lf 103916265447573) (lf 103916265447573)) (node (lf 1089988771729391762) (lf 8855401035659521736776) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662547) (lf 1130534364192292972) (lf 16443662547) (lf 16443662547))) (node (node (lf 153935386165256) (lf 1080962877555081268) (lf 153935386165256) (lf 153935386165256)) (node (lf 105565532897448) (lf 864785692092792876) (lf 105565532897448) (lf 105565532897448)) (node (lf 8389369933) (lf 1130531058946473992) (lf 8389369933) (lf 8389369933)) (node (lf 16980549869) (lf 639588118269378572) (lf 16980549869) (lf 16980549869))) (node (node (lf 127005338443943) (lf 131948912214083) (lf 127005338443943) (lf 127005338443943)) (node (lf 4362575929) (lf 8855355985369596788782) (lf 4362575929) (lf 4362575929)) (node (lf 6778560549) (lf 1130511268542185492) (lf 6778560549) (lf 6778560549)) (node (lf 3162407) (lf 1044913185855504398) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134560903) (lf 3309933) (lf 1044953873154637880) (lf 10134560903)) (node (lf 1071961176664260774) (lf 1080950779504394270) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1663115) (lf 1144014369366638646) (lf 1663115) (lf 1663115)) (node (lf 139104127590605) (lf 107762542051396) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1225023080049508360) (lf 783720904101576748) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 34638307581975) (lf 8855355982071061905448) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881943) (lf 9371909871923351961676) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104664576181) (lf 972855593964519432) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10671546511) (lf 1080963973643788342) (lf 10671546511) (lf 10671546511)) (node (lf 1564827) (lf 963864884029325356) (lf 1564827) (lf 1564827)) (node (lf 15101321375) (lf 747682759690207244) (lf 15101321375) (lf 15101321375)) (node (lf 17114734785) (lf 8781388846397831544844) (lf 17114734785) (lf 17114734785))) (node (node (lf 57728185999399) (lf 1144037461594194016) (lf 57728185999399) (lf 57728185999399)) (node (lf 1728707) (lf 9372026949020989390894) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 1130511268676403222) (lf 7047274535) (lf 7047274535)) (node (lf 3359035) (lf 9002839851673342902292) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 8707691947592964833302) (lf 1597573)) (node (lf 828755251310133384) (lf 6420241643651337650206) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14430052551) (lf 8855337974269622157364) (lf 14430052551) (lf 14430052551)) (node (lf 62129453998121) (lf 137999715794980) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 109962438189190) (lf 3473789) (lf 1044943972181082182) (lf 109962438189190)) (node (lf 7583834153) (lf 6641611585233067819048) (lf 7583834153) (lf 7583834153)) (node (lf 8707854107422429315212) (lf 8265060184905422045248) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735727) (lf 1130537660177088582) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12080816260) (lf 1144008874291871788) (lf 12080816260) (lf 12080816260)) (node (lf 9076653869361651925142) (lf 7379481350381815316524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761939) (lf 9372081014206750490710) (lf 761939) (lf 761939)) (node (lf 140204310323415) (lf 8560036922513145774088) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1351717) (lf 1144021520621748288) (lf 1351717) (lf 1351717)) (node (lf 12953559221) (lf 8264952088618760306734) (lf 12953559221) (lf 12953559221)) (node (lf 843877) (lf 1107970729880502284) (lf 843877) (lf 843877)) (node (lf 3514795) (lf 9076861010750892507148) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 891802891542118436) (lf 1409392645)) (node (lf 3020201997) (lf 810734799982854174) (lf 3020201997) (lf 3020201997)) (node (lf 44535120437257) (lf 9371909858729212428340) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 91269867634726) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552835723) (lf 89620801552414) (lf 1108019663248212084) (lf 112711552835723)) (node (lf 64325255864357) (lf 7896017203845363302440) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192781) (lf 9372081002112122585152) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194665) (lf 130856380489838) (lf 7584194665) (lf 7584194665))) (node (node (lf 963857191810515078) (lf 1135002774548742190) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3825639465) (lf 9371756731943835041836) (lf 3825639465) (lf 3825639465)) (node (lf 1728667) (lf 828747552714588168) (lf 1728667) (lf 1728667)) (node (lf 206715971502136) (lf 8560181037701221892104) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 8412526040113556504708) (lf 1008918479804039244) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341855) (lf 8265006131814288850990) (lf 8523341855) (lf 8523341855)) (node (lf 1990819) (lf 1062934733740933134) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 9002749776382260445198) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7231862348606289805445) (lf 3539297) (lf 9076626837863919976486) (lf 7231862348606289805445)) (node (lf 7449468967) (lf 9298023791147809767454) (lf 7449468967) (lf 7449468967)) (node (lf 1044953874296258756) (lf 7896107283534492270646) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 110016382146554406048989228) (lf 138001057972280) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11745353871) (lf 900827139132686376) (lf 11745353871) (lf 11745353871)) (node (lf 134702322458773) (lf 8855301938875533361192) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308438262509879316) (lf 9371954905720602493000) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16309182643) (lf 1130537662861443182) (lf 16309182643) (lf 16309182643))) (node (node (lf 1269899) (lf 1144013269854871604) (lf 1269899) (lf 1269899)) (node (lf 1007677) (lf 9298023798844391161900) (lf 1007677) (lf 1007677)) (node (lf 16980386013) (lf 1130534357481406472) (lf 16980386013) (lf 16980386013)) (node (lf 2089087) (lf 6124985642184786214924) (lf 2089087) (lf 2089087))) (node (node (lf 127005875364007) (lf 139648916504660) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581247) (lf 1008901980485746734) (lf 1581247) (lf 1581247)) (node (lf 15638241445) (lf 1044920335634071572) (lf 15638241445) (lf 15638241445)) (node (lf 3326247) (lf 9076861011850404134926) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 9076843020541638803512) (lf 11208351879)) (node (lf 8781505959233624260750) (lf 9298122870339612098590) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388872717) (lf 9371909859828724056118) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298240007368016167116) (lf 1044942876092203076) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14161191059) (lf 819749701120606252) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 1080956277062533160) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164807) (lf 9298239989218691383372) (lf 135804116164807) (lf 135804116164807)) (node (lf 138554908754100) (lf 8559955857719852957704) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 8191210140077751713934) (lf 1144014371850010678) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056371) (lf 1144008871808499756) (lf 2056371) (lf 2056371)) (node (lf 2089183) (lf 882790748511567884) (lf 2089183) (lf 2089183)) (node (lf 16980385985) (lf 7305739392490930634764) (lf 16980385985) (lf 16980385985))) (node (node (lf 7046766629) (lf 1135039060579942512) (lf 7046766629) (lf 7046766629)) (node (lf 97926681115941660810297348) (lf 7527091336166825705524) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798663) (lf 1044920335768289302) (lf 7986798663) (lf 7986798663)) (node (lf 3350935) (lf 118757188567060) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3457353) (lf 8707908120375079010326) (lf 1597575)) (node (lf 1044936279962468488) (lf 774706002963824670) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 118210990497927) (lf 8265060178308352278580) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789404841) (lf 1062939682415673380) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476770955) (lf 3383707) (lf 1098997069622706246) (lf 11476770955)) (node (lf 1466419) (lf 7527055300772736909352) (lf 1466419) (lf 1466419)) (node (lf 16040681615) (lf 963875879145603136) (lf 16040681615) (lf 16040681615)) (node (lf 16040943791) (lf 16846094416) (lf 16040943791) (lf 16040943791))) (node (node (lf 5838725143) (lf 864786796906020910) (lf 5838725143) (lf 5838725143)) (node (lf 1515577) (lf 8264925065921484406828) (lf 1515577) (lf 1515577)) (node (lf 12765696389844770111562) (lf 9372081028500401651824) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 1144050111280365782) (lf 828737103596027912) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 88255274414894044026257412) (lf 1080973869248479299) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16980091061) (lf 7084369475098456277038) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 747682759824424974) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 6051207674188580175886) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3539287) (lf 1044925280483409956) (lf 4630683653)) (node (lf 95119232770189) (lf 9371756724247253647390) (lf 95119232770189) (lf 95119232770189)) (node (lf 12101532530700077023240) (lf 9298239976024551850036) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16040943819) (lf 1044926383417786406) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828891447050372) (lf 1008913529518686238) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593337380) (lf 9371756729744811786280) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7583965257) (lf 8855355999663247949896) (lf 7583965257) (lf 7583965257)) (node (lf 132507192107241) (lf 1062977065811017832) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7896026205551422750854) (lf 819754099167117364) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 466985) (lf 819749695819005996) (lf 466985) (lf 466985)) (node (lf 1810525) (lf 891797947497889800) (lf 1810525) (lf 1810525)) (node (lf 2089211) (lf 1044953869933412360) (lf 2089211) (lf 2089211))) (node (node (lf 56628540203047) (lf 1144026468625399884) (lf 56628540203047) (lf 56628540203047)) (node (lf 17114341567) (lf 7527172397661583638574) (lf 17114341567) (lf 17114341567)) (node (lf 7852597349) (lf 1130538755930636302) (lf 7852597349) (lf 7852597349)) (node (lf 3440927) (lf 7231952417295469838350) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 9076861025044543668262) (lf 2617319431)) (node (lf 91277957943849737030778894) (lf 9298059819944828796958) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1044953874296242312) (lf 9371846809433940754486) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 139104127639725) (lf 1130533261190987832) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5435940877) (lf 107213658685480) (lf 5435940877) (lf 5435940877)) (node (lf 9002839869819446395028) (lf 900812290088566824) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 963882476215369804) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852679253) (lf 6789032397843495747592) (lf 7852679253) (lf 7852679253))) (node (node (lf 156136825651212) (lf 900827140072210486) (lf 156136825651212) (lf 156136825651212)) (node (lf 11585104751533025017898) (lf 9298059827641410191404) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6510338135) (lf 1130538755527983112) (lf 6510338135) (lf 6510338135)) (node (lf 14093884496544365527102) (lf 972859992279531532) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8486322021408760414342) (lf 1080981565829988419) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1581241) (lf 8265105211006091182126) (lf 1581241) (lf 1581241)) (node (lf 16443547845) (lf 1130537656821645332) (lf 16443547845) (lf 16443547845)) (node (lf 3375413) (lf 738671708118220820) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 972886384317087812) (lf 13356032135)) (node (lf 7583686701) (lf 9298239963929923944478) (lf 7583686701) (lf 7583686701)) (node (lf 100344237589254090412032012) (lf 9298239977124063477814) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298226494919463764140) (lf 1071964473856475204) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7748434236364146507923) (lf 918828887084204067) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 8855401018067335692328) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191327264458147414166) (lf 1080981565829988436) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 675614716265152520) (lf 2023543) (lf 2023543))) (node (node (lf 15033958558) (lf 900827140743299136) (lf 15033958558) (lf 15033958558)) (node (lf 9224227824150015983770) (lf 9371909854331165917228) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401457348688) (lf 85221547048972) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 139654889996480) (lf 9076626823570268815372) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 7046766601) (lf 1144052854756982908) (lf 7046766601) (lf 7046766601)) (node (lf 125907571875973) (lf 9297978767246163886132) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577798375) (lf 1130537656955863062) (lf 16577798375) (lf 16577798375)) (node (lf 3506497) (lf 1071975468502990868) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335443) (lf 3440973) (lf 972868789983297572) (lf 1335443)) (node (lf 11745468587) (lf 6715398556030482104350) (lf 11745468587) (lf 11745468587)) (node (lf 1646665) (lf 963869282075836468) (lf 1646665) (lf 1646665)) (node (lf 128108474212521) (lf 1130537657895387172) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7453250302387237781643) (lf 3539327) (lf 130856380121168) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 8855220874082240544808) (lf 12148170899) (lf 12148170899)) (node (lf 130856783528134) (lf 1144019866924777536) (lf 130856783528134) (lf 130856783528134)) (node (lf 17114718383) (lf 138004547862608) (lf 17114718383) (lf 17114718383))) (node (node (lf 100615985488019) (lf 918841538044854318) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543159) (lf 7084360466799689891884) (lf 4362543159) (lf 4362543159)) (node (lf 2056413) (lf 698139315229851656) (lf 2056413) (lf 2056413)) (node (lf 1144050110474928310) (lf 9076626821371245559816) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 99517145063557) (lf 1144024264971190339) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592303) (lf 7896026214343152943150) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 1130511268139532302) (lf 1925351) (lf 1925351)) (node (lf 3408153) (lf 6789140487533087719438) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074084997) (lf 3539291) (lf 1107975676206120996) (lf 11074084997)) (node (lf 1062952877763674276) (lf 7896026205547059920926) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 110514274869385) (lf 7527136373262611120182) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 1071947981182058534) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 1134996726899245086) (lf 1171471) (lf 1171471)) (node (lf 134702591025331) (lf 8264961092519480180776) (lf 134702591025331) (lf 134702591025331)) (node (lf 102158438002440724053245970) (lf 1080973869248577608) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507124990184) (lf 1130537662458789992) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 3825377289) (lf 963869287243235380) (lf 3825377289) (lf 3825377289)) (node (lf 106115288703145) (lf 9297978762848117375020) (lf 106115288703145) (lf 106115288703145)) (node (lf 794717) (lf 118757658787848) (lf 794717) (lf 794717)) (node (lf 14020088513050675347548) (lf 8707908112678497615880) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88859811120682653817520134) (lf 123156241842260) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819226783) (lf 9371846805035894243374) (lf 12819226783) (lf 12819226783)) (node (lf 7315693637) (lf 1130494775867523092) (lf 7315693637) (lf 7315693637)) (node (lf 3195173) (lf 8560117990604973473806) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617434119) (lf 3228009) (lf 9076689898154307928120) (lf 2617434119)) (node (lf 105015105872015) (lf 9298077834343338311710) (lf 105015105872015) (lf 105015105872015)) (node (lf 1679563) (lf 9298077847537477845046) (lf 1679563) (lf 1679563)) (node (lf 132507057823917) (lf 1107986673805738040) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 106505) (lf 1080971124227833896) (lf 106505) (lf 106505)) (node (lf 31339772698647) (lf 9371846801737359360040) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 1144026463994544204) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566517) (lf 9076428662987640897544) (lf 8389566517) (lf 8389566517))) (node (node (lf 1288081172555022350) (lf 963877534855512118) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1548443) (lf 8265060173910305767468) (lf 1548443) (lf 1548443)) (node (lf 6376054815) (lf 1130484879725854732) (lf 6376054815) (lf 6376054815)) (node (lf 17114833137) (lf 7305649320498383061004) (lf 17114833137) (lf 17114833137))) (node (node (lf 3825541159) (lf 1080987066810892384) (lf 3825541159) (lf 3825541159)) (node (lf 680003) (lf 8855446057362144362542) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 747682760361295894) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 972878684514353172) (lf 3359031) (lf 3359031)))) (node (node (node (lf 598025) (lf 3449251) (lf 1062957271447371844) (lf 598025)) (node (lf 925743) (lf 7379472340983537303592) (lf 925743) (lf 925743)) (node (lf 130306960629957) (lf 900825484228100160) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438324271) (lf 108862053679174) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 696341) (lf 94563637682220) (lf 696341) (lf 696341)) (node (lf 100617327796375) (lf 9298167911833444024360) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 1135039055815114836) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800631) (lf 738665111048454152) (lf 8523800631) (lf 8523800631))) (node (node (lf 303139) (lf 105558753960000) (lf 303139) (lf 303139)) (node (lf 532541) (lf 9298239971626505338924) (lf 532541) (lf 532541)) (node (lf 193520556818512) (lf 1044920335097200652) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195139) (lf 1062926485121794060) (lf 3195139) (lf 3195139))) (node (node (lf 128104447402149) (lf 6715371534432717832222) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412634141899923931268) (lf 864790090139303988) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 1130494776941264932) (lf 16040911047) (lf 16040911047)) (node (lf 3195205) (lf 9003056024455457079316) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p36154 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x80c928c2fb03ad493e1ec802d07dd49361158672a46f0f8491b524ba41619ba924c4ed22a1491e36287470dd549163d487b4a487089c1bb5237809648da920c1810be606fa91fc5fb22c148f63ad903aa477222c4228578a4730094016902b07c2173491bc447080148d63f7880f236548ce02180bca3bf0eec8ef52318b1a1412917d035245b1634285522b89da48a62c68508a44f1c7481e5225a07a13247eb5223827a400a910c2cd0215487e003921d8026041a90dc7690e35486642087cca42f06040df9201037a0b7481f8249242b17f43ad91c70b4e1a82909c4092423460442d520f849e06f2906c6712417169c375518f8fde203c20444fd87c610fc8c744fb89f6148c27e45878b0e4826285840f0a09481e2eb9190a19b0f848665205805a0fb423480d901be3e948df8f60a407010c8df520185d247aa8ffc5ef09ae102a8fec06701190c4e301806b08390c461888363062547ee01d91cea3f3172c313403582fe00d28fbc06b0bfe138c20e51f58dd60a8433c51eb830247aa8f9c03f00d602328f8c4eb083947be0058007025947b6003812ea3d7179c02f81bea23b083416dc44d011d0b5e16d835b05ad1bd62b4840f09e904d603b911c826304d400981308ddf117c25046798dea166437746758cf2165c33a51e98a9a12428f3c6df0dc632728f2c4a7093e027406851e3812a02ca8f0c11f01e2477e16c834283b30eec1df81d8a3bb0ee418551db81d604ba7c5cf8b1ee547662cb86a0a3af174c8834f8b9f161ca47c248079106201c204419382fe00c411a8192a3ab1b148e351d381d6042a8e8c09501a1473e04a80b68e3f1cdc39a87768e371c6c2d0871ea39b06248e5c60503b144a61d991288fdb227c1ab87fb0fd94726177889b0fc721fc3f151c78bfa1d6c38c51c587c2176c20151c3847e091c11080b4a3831c6438b830909ed46fe04a80b4a37b053c05a51bb8316088401151b98eb61a828dbc2e1037d46d600a85b0a36717cc204c3db081142be857872920d946c61ed8063081546be14e8376a0cf1c9483351ad8096041a8d5c1890c0216c28d4c5650941469e03291729dbf038c0728ede90bf217c3eac8770fa9469630981bd2347214442d4895912a225c41351a18e463aa28cfc433084e34e28cec21f04c9466e72e82ad1bad466608191978dba375a8cac4cb111a20ae43f882aa3271a7c06884a0a3230f84224918f808210028c6c5b10e721b2c29a47c787b606043e38807037e1c04205518b8bea18928c4c327066a30f2444c17f2226065a3c4c8890f1221142bd518786fe0f2243ec88d0e561e2e3c5887c8e7f14f439f518587b20fb28c1c3db080d46064418806a2ff14842998488a2fb05fc0c9517b80ce02228bcc21104320714044473f8e621cfa8bac73922e945de1ec85b9085a0fb28bac6c70a6900d615685bb006a06528b9c21f0136034205ec0eb020d02e605c8009017945c61d3811502c145be39986fd0ea145b61c5864d0e851fde425884d0fed45ae26e91150f6d0426084800b021d02460c3803f0bb20b2c10381ac811f0244003808e8f03012c1fe477f800a1e043bf51698afa1d5c8b3d0bf10851e8643f87a0a2cb0f043ae51638b9a0fea8b0c18905f2080c0eb515f8b76064a8aec4e90839456e184871ca2b3026c12c80d0a2af0a941bb5155853a0c328a9c16701a20064097515181d604ca8a7cfc90e4e3ef23aec7370eb945361f08187009a008a8a5c5d308fe100a8a4c21f047921ae441886aa28f36cc6d88534a28b176c02683fe9007210440147c582ce04b400c80d08f7f22143df471d8d8a1c723c3c7870f89027e0a7809ea28717fc3038266a283153489fc45f091144b60cd80228f6744b43d9513d8cf609aa3c9c7b30f26210c2be513b8e6e076430086050eb944e630281d6a26f06240ec513581e204b2899c0eb025944c634f912f819e09aa896c897108544ae0679129843e09aa893d1190af944960c4860703b1448e89187610eca33ba891cce90ebe33aa432c87710c944860b88a5c8fbb1b1437547918f221f7288fc8850ffd447630381d6905f225c417511b8f52211288cd0c71089445e4178897110d20d64268834a22b1e2c4195113900621043e15111872243da887c7db10fe1eaa886c7ff110a2172885c27f174d442636f83870e81441e3188670a20b1f6c43f888ca207087c13351018bee188a315c5950e3118a631485950c5543fe3c78890a1fb028431f90f6a1f717f438c4873875e28e23c6c78d10e5436e1c490daa1df0e1487750f9831606341bb50f7843e090a87ac293050e2d52879c4630a6943c639a83990cda1d32867c731219d43be398854b0dbe1d02876d0d3079143ae3f987a991161ea2874c19921cf0e5411e50e587020df45ab47d991161f62871c3e507ce14d2870c4bd099d437e25e84dca1bb0af486b50db8a9619243a150d9853a435e10f839506ed43562a58154a1a7431c3f950d18f2620bc26e50cf8a961d02866c5d70801432e3de885191061f1a3fcc7910ff11df63be88510b251f4644b87d0a193067c10a50c791162222862c7f12187225c3d950c1913a1ee642687b8a17f225c44a50bd872a08fa85dc59310b6220c42847af912a225c3f8478f8f1e1eba2c0c53f06fe05522bfc5810a1a15fa85cc63d06e214d285bc465093d) (ReplayFast.packedGroup 6 0x40fc17e9248a46307d49475227821e17941ed840b09aa48c2184c727207e18142768309244d4abe1848132a323097c08785b30b724642956c45f09194aae0328088a4ff17f493f51a58302093c35591a4a553468c309462da07218b42e887470d821baa953c631216d4a9608783078bca0c1a951c37704b2128a950c25f253f04cc0058086a27306241849138a53b4844309529b8a5613fa94cc56909f14a5e2b8929388be127a928c18924a120a64458828a51745d429a80f3098d05e62b881788c87060412a81bc8c5b043c1ec85b907da164c30984690c5a1a8c32190390ba24a4a1f7c3d907dd06fe0c081bea4ff1d6c38b51cb80e6062418491caa44f043c3949226a48f17449235265901e043c91dc5e5081104d60c48134a41f031c011483d8302483a419c4d90a2e20cc43f883c8693043c391903d059a0f5c1a4425fa06a4a5c12f413585f204d277fc0990a6911f62dc85e10d56184a12fc25f20690f4691d882884bf3bfc8178059021e10ac2f283db07a207dc12f901d08fa409491884d50816203442087cd25164902281c5e5242511f612f901d1dfe40bc02c810f085617941ed81f7027a400c91884ed09aa40fc93f840a84bf3bfc281902508fa097c801447d821e3bfc9188609027211f2928c60524a1140e77f810f0c12140c09f847d9fae48b423e84528a0740bc0878eff08560f440fb86090a06114c09e9003027e3f5c8acc04b0179140e08787290e4e40f481f86c50c0a1c5c3ad903b0d562b6c3b2850287a3043c304821924ca400c1098eff04bf0be40398e0f1c1a03647d281670f8a44d48ac825f06ee0f440b9522ba45640fa932d265252f163490452659dfe04e47eb810f0c12084c9168453246211f602583e10312383c70680d901be3e947b0806f012a4994011848108fa03bc91c52958ba218c4949c7470cdd4a4634f9164a51f1abc30951f180ea47c2946c4990a6949be1f1807509e610728b4c55922d121de1e28172894f117c29a44a389461494253486d90ee21b292ec2330b7e11cc93d410f821e40d292ac03d011921c634187cf0fde21c2911c167025d1f9e0208088821f043c20f922c8383225c3f38356821f043c0e080711f4a01ac06c8efea06f17e492a41c1821e40dc817922324de40d4034901d00ca3e9412680510be60604106844d24ba0704945c2dd24ef0f5c1a35191a32240aa937c10f1dfe49bc93b5285872a0b62937c06d24dd49de8018eff0272487c7eb52738d8a1c5a911d273244549d60ed808ea4e7019c8019025000e004c09d81071fad488e77f9025244601b47d2813f1fae034c9198f60a4e3172431886b70ce5498e2648aaca4330b7c920410fa06e043c77f9219088a49d49399003204a11149425219821e3bfc81b9277205e49c4812928b2006081480e921924c6022290cc5f300c60604004800b00763d8406a8fa502ce034409691b304920b7490c880ca51740d42269285a50a0222944c18902694a1e01e8088a50b00f409d8fd6a44b018c91291b6a5070e4411e5277a4c649d6106808e88030f842005271a4c6023a934c03d010d498e2269034a4bb17cc03183db24c61f3a90cd2190381496e295852509e949663ff888500c64962929c03b010d48d601d8088a2c317ec102844b24b91e664418798821f40dc93b810f24ea043c06c92711f4917be0b384a105eb14ac27a42c787c2011c929410fa05e40d493480df1ec203647d2807d021e383c7069235204a496c81f85ef203a06242fd916103aa075c801825f04b20bd409c83771fae0f441638348a4b716cc92d5269a4d240d2940c33f02e549a606f8f6101b23e9403e810f0b6648d48128203203a17bc81f925ba4d240ac2e1903d0d8a496c7eb81392006059c27682fd026149fe93391b6a4fb117c25251b7830246da93dc62f0c9d49e62e68624821f01f4087927781be3d82087d26f021e40bc9389275a00649ce81a91f18bf20f8c8f852718bf20f8c7078e0d027240d47eb844124ca107422f849909be14d42c4850aa3e311048f8526f81b23e92902c5a30b4a008a087c10f240a4072935c3db05d247fc9209267a4322032902d205207e17be0c085ef00b203647d29267101a21043e69241037a0b7417482490f8a400a087c0d901be3e947b085fb0312383c7069235204a4584101900303aa075c09c83b904b20bd47eb837700860b1c08752678bde1022902d20524cd494e24183fea40b494c80e92052069494e2fb818924a603647d29035027a400c18484ed24d549b6240847d0a6949562e69254a4d7059c09852398ad214d2902c0df240a3d848129235827a04fc80192331fad489691a87cea40b037c7b080d91f4a17cc02b81810bee48e4934902b24d648940de82492409489606f8f6107b61f243e788850fde1ffc40783ed07de102c23484d524ca1c74912520587b6015c3e29003236604e44048fd7110a010c3ff9204a4d70f6c02b82dd05fa490480187c9110a1ffc902813900863f5a934c3e10b9a111c0238400a4cf40bc81a915d87c617dc220915ca447488c8125265808603648df8fa4a31f010c05a4307a31e1f3a180c301060e0dda931c7ef101e102c26a8506a4c306240eb525f8bf210f492ec5cd0c4d496e16686f0a4b320248d952378b9a48da92bc18100ae46de2f891b6a4ab10f43115253a04a)) (q (ReplayFast.packedGroup 6 0xc7af910901ba3e727afcf5f1f4540be0338f59203a45ec0208003245240ba7b2cfa308423e827acc08f22f600ec02080250006076c8b68f591ece3ea47d18f431f421794867911f10ba3d927b3c0dd00053d9635991449ebf035c7af4f598006019c8bd80410076076c005813322da009420e90252276177c7ac8fa91e863eb47d086a9219e3d7688691449eb3076c16e916d01ae3d947ac8f671eba016c0df86a9234645128b6d12501ae3d942168f5ca2c71fc41e4515fa28a16e401b885d223e0fba8a9c4670949452e02d824d0bce06f28a2c5b90c2544ee2ff841ca2733ea42138fa2a24b3ea42168fa0a2132184878d26710dd436e2e48622a19f11bc8bb50b980ba40f281dd03b10c1419e2e983fe8a47148c29584a0a07f1734200503d90c217cc126903b901e4a3c0de503983ea077c81050358c020752817d031084240b2801c519200540ae2b286ee90db21b434150258c0e107280ec5f90839400e28e84a09faf03ac8f04fa58a7e15ea7b0d0e32515225e30291c08a13010c28443d38bce0f4a445c5b52461220e02691c48f8b01b43e2487f80da454a43ac1892275216639d90b890af01cc95748558d4e4972426c06324d5212e031921890831c8c833483f82fe457a41dc73122d920e62ae916e8e8b1cc43a2419182fe06420cbc17f032d06560bf819487e30f641f841b9830206e2205c3db081506f60c081bc837706040dd47538e661d4a3acc7330eb11d5639987548ea31ccc3a848258e62436a3fdc73122111d063988740881b0f6c20647438e621d0a3abc7330ead1eee3fd87ba8f631fec3d847a58ff61e92049c84d0125208e426884a8fdf213441147a3909a1e8a3c2c7ef0f091e564208794800b2104002480d90822032410c8751041205e43a88168f2f21d43cb481590fe20523edc87f0fb51fa644587e88f07222c3c1481d911620723f5c8970fd51f7e44b87de897f220c25f445d910611722c9c8590b25206e42b8592903321542c94517907e145a3f5c8390a2d1fa641d8516897f209425f445d903211723cac81b08b90d5e3f583568f071fa41ab40938f2a024a002c78300091e163c280049c1f1d1c2e8920c9c1b169c338488580ce494a437c06324810c4e1f1831283b306240ec41938b82064a430c063236500d60f880348f030f843c0485387c2452a405c3e122c503de0a680f68da31ce43684229831608a20eac18903a9074e0c481d2835f061c0d741ad830e06b20d4c187035106ae0c381aa83a306240e843fd87c20ff2201c3e1080518f639d863c883b0f8c20e42a9831a0aa2263c3e7098d069e0c381a682df052c0b7474d8e6a1d323ffc38d219d0ffe1f083fe87f70f841fd47c780e644e23cdc56f252118b6301926e880f01cc91f43ed80ee4492184c3e12289091e2a890f0821f01740318f9c81d30dac1b2830c80071e6c81780e900c64074123800303b6043c0fa902505f249da001c25f048e019c1848087021e48bc20f879b205e0f6c2f287c709aa101c406884110c203a4031901d04be091c0338309227240fc391903d101222143ff88530002000c020803b20563d842dc83ed08e618b2184c79b205e03a4031901d048e097c100830920491f1e3cd902f01d201747d2825f048e019c40581670f8e021a405c79b205e03a4031901d00ba3e9412f824700ce059c8a981c302611f1e005812e8f37097c1239035088613ac914471d840204d21a2c4f30c060bf438e424784be400c3cd80690f8e409409d8fd7250e400c81a825f08860d14030902e848309041ae82468f9f1a4435f47c784be1e6c10090350f9e1f1c07447cf84be40d43cd82012006018481787c78886023a3cdd003203a017c1a290348b0f010421f808c8a130414272c01901650d1612f834501d10f4e0f191a48693110c03583e30bfe47dc20e84df0926161c29a4345888648b20ebc44307c613a418940e984be043c81780e903ae107c21190352056481c81e87232455075e81a80e9242240949108fd72322043c81785e507b6097c1a4903f0e4640f4903902b006e075c80e81e3234a1f1c81d88830ffa216c1f692490c2611a481c86a325290afe318866e83af03a4908902504be043c391903d00ce383c706818904020be41a3834503a2075c1e683d3057e18049514349a322484481280e9021e40bc2f2825f254a13b417e901d0e36078c8d2923c8613043c184903481d3043c817825f1c1a400c1a48fd70276409481a80e9083e108c8158041240e40f4391903f0b1a0f5c28484e5011205ec032816f06c60d648ef40e9a0060d247eb9035232204ec81280e9205e097c3e7901d23fe4a94100880b207e21bc26b879b0b1a0f5c1a382dd023a056c0bd43498692107c9174349a0060d2480e87cf232240d23e7d02f021e078c2f283db24ca1fbc3e792410232102c406884110c2485a1a4d21106924092908c10f205e179481a922724224aca1a4c25f04024a941a4903ea567464408787290e4e48c481e903f248e40e2913d227205d4ac60ed8086858f174c16350d987724362957c0eb255d4a860208086a3ff097c952903f040201a4087902f0bca0f6c20591ff09aa400c17c92a0a54b01a41009250a42f043c2f281e3234a184c81d86a3254a485a947c7ef0f9d49260f1928ea443097c01e810f00ce03ac910903d0e46) (q (ReplayFast.packedGroup 6 0xc28b6c44522d94b5e2e592d6a5bb010c0864fa380de3e8a96dc5e70b764b663598612a5af17d435d86249f5713247d5486d89aa0b744364f6780de3d9a838c04920e11b2636482a8a5ab176c02692b4a5a7075486c9260a59b01cc17c9260a59701242ec82cf03594ade25e8832a51b011c1fe52758bae100a931d20908ad468e11483768c7318e4114519181de131a8b0c5a70b2e1bc2859c5bb0bc21aac9608030a163015c41e50ad83f604d2852c4eb0876409284cc5db009a1002271c4e309be14d27a0c25509211aa62f086a886930d247a080e52149422e24a928c907b17b441e50718412173c82bc2c90359171615785c4a093171c8c245c58b8a065280cc4610c79400614e830e9f9f09240684f8f808e40fa766c80d08113b2e2fc84410c4d142630381d4869342b476585090692076c22690b103c6415c03492529d9749d41a4d0ad0a120d2484c806b088648d21a4c509007642b41a490711d9617942f990b120ae113410691909d9742b41a490711d9644748584ecba59a3b34034806520ae3f3c8a5885110b63b2a766c5090076022496690ad083e1124852908b0b1e42cc8b0885a9d9742942c7c6b3084e184a284cf8f01c642921a4d0a50692038c7c74349a15a163c226803b22f640641a4908b246e498a1a4c58f00764b2c10590490072171c856844d2346415c7658349259e1f243df917d25a60654115900105561422765c58f1d9a3b2c0f581df20924adc82b52cba15a0b6c2c75263827640023ccc7990f79163e858858f214942d68c2910d0c25163e8568729216a481c84581f506921acc216914510b6163c2219099216645868679056a16710b43598f5d1f1e00ec8a2885b230201a496584088b1f07d48568729216a481c8458349085a1acc7ae8f8f0b1e415c03492348b1f07d48568729216a481c8458349085a1acc7ae8f8f0076456c9558fce869342b47668ecb0b1e42c42f085e521660d2484c458f8bbe42b422690a50b1e076c0f586270b9e41222c7d0ad0b1e458482b85f30bda426485991f1093640647e7805f05be09340dc5161a15a11342ef83171d9a3b2c0349161040a4adc845925523f2412480082d7216a0ab4931458fa15a11342c78ecd1d961f243df92d520ae01a48b08205256e422c92a904925a6400296ac5f30bda4264859849b01ba3f3a018c031045e45f2969c037055a0652968c4d508194b3e02f82df037d4b3685685b90b6e422c90390b4a59701747e79221010e07f482452c980d24a1a963c5d903594b161ca90f6a56f082c01f8069256d4b0e2e781aaa5831efc42e8612a57f20143c38194a57b018c2f9883ca34b17d48d252bb807e022295cc03f04814ade2fd85cf256b49840ea81ad21b206aa959c5db03594abe2ed81aaa547111404752a18ad213d294ec7bf03294a5601f8086a52301949505221807216ec309885d223e1efc8c2917d08d208ac8fd515b8bce48827b2c2f907da3d9494444918bce07a40de448b8916147424850358be6018c127903aa05b199435f4fafa27e117c28c849e9f4709847cfc601226d3d9e13090349ecb070c06781309ebb3d747ac4591898a1b3407b410f8b223d9c087902d1f45043e7b3810f00d2000c7cf808700763d927cfcf67021e10147cf4fa98c0a456a7cfc20504023ea47cf8faf09454a2e2bd87e9108949de2418402a4e70a74168526f8c0a0752935c8990ead499611385b0a4bb07647d0524985f204c2920c5290a6612827d0c57102dd3e7631c8f43812e08a2087c591083e000c0878f671f3a3d0c7d185f31f4e11342248fa91f42078c91fc6b3227245127a1c41f088a01ac21f8fa91f42179c0f186b31e86451291ec57502ed48c62fa85c90d6e18927d8c5c90c493ebe39387291f6247dc7d7522f80d6021a915c46d22ed48a622f8486a0830ef41bb50338aea05d2818c067010d40862e984029e87217488f8f5924a63d0a087c591083e076c087844d088a407c7d3805b207a40c2087c59103b6107c0878fa9204242e481984432081489e365927ea05b110c7d3410f8b22076c20f8003205a3d9c7ce8fa30bce1acc0878fa708923e849099144a05b076c20f8443087e407c7d385e7205a48862dc86b30c26216c428914a8d531024354929ca3ef1b1493f513990b6433e8c088609f5b1b2c2634f978a9a121a2c8c0030b223d9c03492351ecb038c7a14f598066433a2c8cf670b2245b47d18f9d1eb23e5c7b2808f03b6083489c4fab8b860fba2c8cf671eb23e747b28fa90b22000a436c1bf24ce102a2c8cf970d6616447d181e30bce218407191811e86216c8a286131f4216d41638faa8b2301ac2c847cb8232102a2c8c1e30bce017c189913b1f623eb4900824f07a61f2c2c8886ca27347147cf51258ae20eec0b74f91849a06f27b2c08f1eb23d9c7cb800323ee44948b68f65246e3e44106813b1f3d449689c8fa9224a0c4c9038fb10e463eba90cc205011d485e2e683fea4231a44251520d853a0b4a8ffc211011d47de7b38fa6a3c3045c20651df808201ac04451c585be44228e0c4a508be46ce04c80b4a34b1aec31151a3840a4646034808aa07317dc939501ba072409c0f1901aa2df174c956516d80d64072817c57302dd3d7e231809e9c13382470585349eb3023c7ac820522f6076c033800b02660b74817901d0076) (ReplayFast.packedGroup 6 0x10f41b393bb04ce23a2739c43d06be0dc4121814d06ce053c81e8e1711f639cc133818900460f849e2ceb7278302a46c14e739c2e23a647488070a660534294814f1ce6062401193bd87c612a29dbc25101a2356270bce17276e360a81ec43d06be0dc41218533029a0d9c290814f091e0f84011818904ce201c73988e91c2e4f146c14e17845e08cc70b4e739ce609441268e3e9ce714cc29485210a5e365c1279146900f053c0a580d0887b0d7c1b882430a6605341b38521029e4ef4739880704ca4f0421e8187229a3f3c011848f07c64f246b38d591ade35cc02d903d084610946bf820b1a314f2611993c911d110f61b3835f06e2090c9de880704ca39cc299814d0a42053c9e28233087a23a401183e1091e4f2647d84731c4e09346ce53c59ace35646b1824d046223a221ece7304660d7c1b882431ce6201c9de93c1118a167429985290a42123425088fb087a3ada9e0d3bd0a6614849e2848d27813f3e0a6814f1f9d4f160ed93c4900f39cc1af837104864ef42998521091a201c0ed93c1278b359c0ee81e31ac64b0c6bf53c1829a053c11988fb1d6e11c48a68e2f03ba000a403c49b029a053c9e0823311f63adc23883e1229a38bc73f8023000617cc031859d03260ffc3de841f100d4f060a6814f029635dc35893c51ac608c447d8eb707c2008c9e08908a78b05340a7814b030e45340118eb713624f0634880d09f9f06ac0c3859b00453b361d083c891f705340a788f911f6008a75bceb708e211b46b74eb79aee11cc7334e899d1207740f68d2a9d1337f40f08d269ce70d7c1b88243029a053c73980231b06061c70b822f1d1202a447c4e898a661484246443d8a66148421e848d07fd10f621f843d042539ce1af837104864ef46c185330a420f842478e731d12385c11788fb08de3a72744c59b03563a2475b820b27893a260ed8e3b07c63a2403185f307c239cc2118ecd00c617cc0a7814b0f9a452c0de8fcf1b5d4ef6299814d0a42053c0c4802307c2166c24793c11b064ef470b81ab278f07f49e2c0df1a914ef611793bca783148429983e1091e4f049dd53c383de4b06960883ea783148429983e1091e08c447d93c11ade11b46bb53c187c211cc2388e66a77f037c69953bb8b364eec11993bd815223ea9ddc14d1ac606ac0fd81fd1ad6346409f81071ab54ee66c38d830b6a0d7c1b88243029a0d9c0a78d6704ce093c47482311ac6061c8a680231ade0f8c6b9806308460f4a474c14d029e23a44738022a76f08c46b153b5829e05348a68d6f007e012468c8d5b0862457c2648d8b0bb204fc6b581fb0351057e08b815ea5ab181c03b92d483530b2c0d453b3815a055a9d8c6530cba16c2908c40f019e48429d7c7e30fe918de39d86370a694eb60c5818904c94eae29f92fca7530fd422b53a78242049c01153a58a1613ea9d1c22504d54e861f083e5090d4e7e37386e90b614e762ac92e72737459c2bd53998b42165437853978cc2123a9cac53f27014b9e1d492e6a72714fc9c09391a23615ea9c7c53f27024e3688d857ca717105422753898a56149427c538782c61ece3d9857aa70b42fc86183af26be058c33d80bf09514e0e2b4929b09514e061c480a702ad41f683e8f33084a423a9bfc1c304d14df62ca859f0cee1afa9bdc4e3094109b68fa82d084d309b41b28268907714ec893883aa6f31984243537783860c429bac1c326e703a413353718dfa437a9b7c89b0ea94db637f8c3ca6d71b7c3718cc083a718140e953698a7a1fea9b3c4c301ed4d9603781d0a5134a242515363a69222329b0c67d26bf0ebc2b08756a623119c04f474581f24c420acc38902b21b943d888930e894d762a387428fdb1ccc37f82990fda1d529adc6fd10fb21f43ff53598e564bc43aa41658eb243040b2513d817e44f29abc67d0ea54d560e18266a6a718b425152e78ab24b9a3a2c64d0a8e1d129a8c54710750ade1aa822d056d44163729104a69f0714011534d86a20ae29a5c67b0ead4d2641584cea68f07348ee5345800a206a9a1c65f0caa16c298fc55d263d4d061d18754a67f224c97a533d870e1b943a0533b906a137244ac4bd0dfa133c44a8754a673066416853378bf6188a99ac67d0ead4cce14e82d4a6631494246532f8ba610023c8c791105907260e4830aa65b158497552e98a861cac97487408fdf14ac24644758fde11d2882c387220a1d02995c7e30f6d4ca60e983ed0d32128a993c60103a54c9634783c104ce01bc1355323a17e1d5a990c7b110594c7e37e8754a63b08f42ea81aca6370e342a5863f0e854c660cc9315262f1d1c11f531583320b4a989c4190b614c4636982d4a61f1bfc627530d81f20b5a985c06f00454c2636e86df18154c1e4118576859b0b3433c5305875e1d54981d0c102c54c068ba86f0a5ff028431f8242a5fb03f40aa5105a20a0ae297dc2d925f30dac11f52f78a861b743a052f58dba1ffa979c72b25e31e2c44d52ef8e0e1d52976c11905dd4bae1d492e78dfe1d522a0d2e708ed05661c18541015a040c0ac52e98f162232973c8210f5920d641a889c8fdf1fbc44852e5911e208423c52e38f521e7a803c5d31e1308f477ac2230cdd3bce0e1826480ab015477a806300c23bca77ac0551e12017c77a405580aa015c02c90068063171c01852e18b9e00fc0d552df83d6)))) (q (q (ReplayFast.packedGroup 6 0x101429985291ace358c0ee923f22fe44e46bf844b1c2e127a89cc1dd084e44e496d523f829a053c91f8d6f0ba601041ff8023083e16ac81a86730d72361a91fc5f3084240d46c39271247e35fa0d4c1a90b520d7c1b8880f047a064c2cd85330a420f84244867306ce201c940c69104cd49361178e04835314cc20281a8901f23a4299814d0a52053c0c3803f00460f8c250903d029e05348a6818711d200fc011924d01c635bc6b384210be6018c0a7803f029603441248409101e4a3c95881bca49b0f8c902c0e31ae540f681e8e7f1aee42c4865c0d51b4942c61b88367029e052c06890a58936099a81ece2f1aee23a40c9814f0296018c2f980d51b4a0344124903d000607740de87c90f9a1efc406803110c2399c20f8041265d40f62f98063029a053c8a6803f1cce4ac40de87cd101a218420f84230116082c74c4ec5880a370270bc5c90d6e385a75dc5fb0c493ade735842f1d293abe0a581769ce708f433a4e598ac24c12719d1f1027237aa6efc36706da45748f8830e9b7b36f409c8ddf23e238ca723c1f31ca538fe013802d1add38ee10186249c37432c0de4e178bea188a700cd37084634ca6f2cde5086210cc7334de59a7610b46994ddd88d24932474c8e91c0137661308dfc9a33346409c8de49bab169c33b4dc18a6614a424f4d8f80c60f4a6c5c0590815358631891aa9a3305340a584eb025d24b60a6810691db05340a7920490d7167c33b46838f0e164a247c5c90d6e188a0c9c1931b06038c74e443d81522d4a0d4c5290941064e1af8371048610f40c988e9035237740d4848f0082038c733448f8a4214cc020848f007a08cc239868301c63722434c03d007e0d7c1b6814b01fa2c8c94082d08d0703fc5ad41a9804a14cc1af852106da3464020803f007a123c6b78e171ac606a46bf85f50d063adc6bd844d23f208346b582d106622c8a341cd5b1ac635bc1af836d10d106a60f7883f0f86200c9158d76832710f4006800f06be0dc412185330a520d9c290852f10b2064c133892d03b61a0c0f681f703e621ac1b6852f1ac635fc6b585cf0bf649440d4486b81be1a0a433c867100646120d4c5b103521b42341ce01087a01044968d610d0623b40f781eb1cde391c88e8e6a8d070dc41b38193087a00fc70b8041007a24b41338249004a363c35381db03d63adc34148699b160b6426482b316491a0e2df862f0c9e218c433886910d6200c3c3868307e2065c2ef85e9020649846e082fb1bb135866a68d6103de07ac75d8e59223a3aba496c43d004a23a449688ed046217048be87c110ca37546a680411ced375647685c1046218bc353864f1c02010475b492d925a3754700cd191bbb038c69d4dd5807e363e6b180e3000535866a6803f1c3524b62df8025046245f43e087c310ca200c4968d871a9a11cc01e8dd507e124b62df83e90c5e1a9c75b864e91db23b402680411a4d23b6699803f1c0923a607280df1aed1f566f28e4705f247ba360c14d029604fc09c8e011bba0be409645eb8ab64e1a0c9c5eb0326053c0a580d50d82034468e46c181be17ae0c9835f06e2090c21e88e9125a385c29085290a6614bc42c80251ac634642e081ed22fa1ef442887d50bd642c46b345eb8c5e1a9c6b185c1004a07b48be87bf10ba1ef40bf800d001e0d7c1b68d611afe17ec10191371ad623b46b783d90bd61df436085b10b9618746c582d3055e2caa2f5c5e90bd6363c6b9915d1af523b66b58d6302fe0034007835f06da012c2e68d5b05a216c415686c111da2c243be85e90d02363c3858b2e9ac317843098431085635bc6b98d7b009642946ad81391ac11f561af83710486053c0a593b714f5064e1af8371048610f4474892d1c2e064c6b187d503b607bc0ee8d7f11f6359a3eac5c10d4e00940a5917d0f821f544038d5904a221dc14a41938a4214cc21e8041091e0d7c1b8824311d224b470b814f029638ec71f81930f82219442a80d501a2367271fc041029e052c7028473162209440688d949c77010471f8e0508e638ea71fc1db008207bc0ee8e3b08e639bc47d8e269c7709e4588492d9c2e14cc2908d871c3638ec71f8d4d0082123c73b8473150207bc0ee892c9c7f037c6c34e3b8b82361c0ed81930f86200c71d804101be353271dcd87004a39dc23983f101be353401e8dd581fe3752474c43d06be0dc41218533029a14840a7914d007e012424788e91cee361c6a68dd508e608cc71d819f01fa2c8a71dca8103c207dc496ce3f1d7623ee2fd81d491d31484299814f029a4534247843d007e0d7c1b882430c5e1a9c47d892d1a3223a46b381d50bbe17ec6bf81f7276923a60f088e8925b08cc9df8473162209e454048fb809200fc0a7814d229a00940cf88fb277e08cc23985bf10aa2c445918867049e200c8c283f1020636f468f81ff0862373a47dc1db0d4e18bc01f8d1911d2359c0ff8d7f0bc24ed2474c24f0bda015c43881bc887b0d7c1b882430a6605341b38521029e10f47398187031e45347e78023091e0f8c47488fb04664eec6c38d6f1ae6359c9dc82670d4e093c6bf892d0416188468c8425123923ee2908533091e0dc41b38d831d8a4f1c1338e3b049e02b448f48e986be0dc41218e73029e05342908533229a123c47d93c106be0dc412185210a66053c0a68e73229a123c0c38023031e) (ReplayFast.packedGroup 6 0x1b0624191bc891f09246d04367891e370406d803506ce17ec2948533000e043468c8261091e12821b3c36701ca38ba1b3c057091e001c08680db006a303c36083670bea34641248da11b63039473f4da18be640ea1b3c1b1000e0d9c06c8da1206a36c2360c007021a011c3608425085e39fa360ce630852399a1b3c37106ce099c403448f800e00d406d85330a5217e436081b11b92110424790b109493466006800f0b9218c435b85b11c2619bc05886708d8334643608035000e0434022804301b636f46e4c0e51d29371635e8e0e9b7b001c2e4835f06da45748f884410faa0b446ef80e51b92000c7538deb1c9a365e15682e317d9346601a8007021a010c6de46c18d8200d4003810d0086011c2178eb71c6637223eac2031d951b06003810d0086011c6e28d191cd500d603c80db0ce600d420f82c71bca00d433980db083e0b1c737842f1d31097e0c38045004500d601a80e51d31014e2e9804724ed00d6339807901b6053c0728035004a00b40158e53017608ec12f403581ca014c715867300a61b041f18c0f0faa360c0238043008a39dc35580348fab19cc02980e50d82365c0a6814f1d1245340018ea11c5e16ec3ea4e89a16203646ce4d9781b6394c00391bc8d83039402986c100e23692360c0e500a638ac36085b901ca014c85880d91b2e3a843eac05707a51b06072805307c619cc6c180431b9238ac1f18d83008a01dc2dc8c0f1d421f542f086ab10ba457c3df86c09c57126c6d2c0d91b491f5623e8ea08d8349343604035829638146e285bb1cee1784309885d0f7e00d409c87d480a719cc7448053004a00b401580e501b6053c72980bb04764084702405380f2303c06d814f00a6039405a80b31c5608ac11d88051d3a097a715c4691bde394a029c0db000e38ac05c846900a6447c6f780e51ca538ae022800700f2303c11580530f7e20fc404c0e504bd014e029880901ca48ec73f4053829e052c02c805700a638ac6d0826101a13a763c3883e9d1319cc0728e7f1d42179460780db0d563a2472991bd017200940238045045638142dd92c09d13179402c8c0f242611f2729c4831ccd384e6e7836d0a5e1d1c3684def8b7246126e7c6310eb61ae43504d67a24e1d0a607c0db03b6359c6f78c0f1c26388c086807703b6359c6f78e131c460434607806f1b9d384e0fb81ed1c25373e6f785330a52373c2544def9ace3a740ed86731a8a388c0f78d269b9f359c0ed8c0f0c02391c96681f703da37bc70985d51c46043400381ad059204e46e74e4783ee391a6b3cd6703b619cc711c0452271359e74e8e8903b617ec0f3c5c91acd07960f28d451a56079c69741f98e260c520f2c1e51ca607a471141e583f2079471b51398baa08ec0d54e9d9d3a432e01d800702193a7695888e98a6614a403288e88eff00f4083411382261dfa06dc0db1d393f3e1b8835f029e02d405c8045047d386e92c90489b0705340a7818900ee008a0c9ce1b22f9036e06d81931b060dc41af8daf847e35262998521029e02e40598047090d036e0c98d830a660534290814f008a3f3c06d85330a52128403280e51a91036e03580711a92036c6d74fcfa29a121c8de4193832603846a4419381ae36bc0508065032537e60538a809b0f15840b14d7f8b6a07a43094d738a960e343a14d6b82361c1c6fc4d63a18a0f22284c0770a1135660a58172981f07840fb8e3691d301ac25048698ac24cb4860917088d711ac3f5480f829605d2339c8e90353043403281a91ab2038c6d241a981aa03746bb40318072171c4078030821b23a40c981a91b0e04343398e99040a48c2339c10d1aee06a46c386731ece432a339c8e90352062489c810d1cce16e46bb81931b0e18c4299852109120dc40a6835f029e076c10081fd1c9a08f4902800325be1efc42e886900460f8c2cd8e7f0ce6108c2f286a3228921a601e8dc9015221a2086c0e30219203e8899184821b06a46c3810d1ece203a086c8e90352062489c8d6f1b0e064c1af836d03b6081410081fd1afe35ac6b186b3085a043401e80851ab60b4415686b9181d043601c85b9029a053c01183e31ae617942c7885d0f7e065401a82ab021a356a6c3c8e90352062489c814d247e3f3c0ed820103fa45fc9388d631afe361c6b78d6b007216ec216847d10ba1efc0ca80350556356c01e810ca4e323a40d48189227248fc7e781db040207f4071917f9aee399c7508e991c9a000c85984231d2a39fc0eb87271d4d3f3e91f85330a4223a40d48189227212241b8814d06be053c7e7917f1aee3a646e083e3004600fc11e800303de02a4540517f91d206a40c48533029a14a40a79271007e45fa938c8e9035248fc0c491392546009401e80e31afe35bc2169270a54714cc0a68529029e45fe011903d87c6127a7e7c22b1f9e40f49024fcf807e3f3a81ec189227240f48bf842d1afe08bc709517f831244e481e814d029e3b148bf83e30046009401e80e324e3358c6bf8d871ab6171c0f786b30bc2457c23e885d0f7e49360818194a47f14cc47481a90a520814951849ea40b35dc1178002a07b49346b74d678d7a18920d4cd67035240f48589204a2ff14cc29485210a5e35cc1178e089acf40f40718d66a27305340a783e10082008a6b3d03d101f03746ac41a983520d7c1b8880f047a40f4474819301c6)) (q (ReplayFast.packedGroup 6 0x1b49114e6380ae3d02729c05b1f2112fe1ef84be8f2b0f743ca445d87ba1172702c3891c0937ae2b08dea9bbb0ea46ee4e4d8aca49f268fc38d1a3d38fe2a692ac9c7700e48244dcf8bfa373a71bc543267938ce01b8faa9c5f019c8ed4e2b89da3ea2713c1e32295372685787230e4e41aa2e2c5711b9106be2ea81ae858b0b142e2448f8bae123a6c1c3e31b05386e02692ae9c2f082c9704e1380ee4092704c3c10d36071c8814e058a924eca700c53f1bfb0e142bd911b275537ae1d787548e8b0e342a587a9218e05543a287fe9bcb150c07f838d02a9377e0e191dc9bbb15749774dd98a8a4e023eac5490fa937261df80cf02dd371630184ef083937062ac857a9b6345bc2444d9d9b3a16c439c82a121ad36ae14f8d2a9b3b071c34591029b2f155c7d24d95825244926bdd16b02c1356e2af811702c1354622f85510cda1232439c3a910e535362bd91670ea934fe1dc8ef29a6f0dac1ad8199047d34ae133826b012a4c2a693c39525f20b4a691c38125ed347e2a581569a3b02a463e4d19822a0572607c15711d31ec44498742900b01bc8e647878f0e12923eac0a902ad1e1e8e88071093d1b060cc82188d530f0c81741af808a08ec0d7447f88f611fc29a42f38ba23582178c2f306a20bc22e2c0ed0d91124602b8490891f012c201425f829a053c12f41a989d21c6a087c0630d5100d695481bc804f009c01a8d3f2196303c06d814d029e06a420f810f021a46f40598e1b08d2120c11585c50312008c1f18d7b091d1716865814f021e0434059822b01b646f424184691c3606a420f8c0f029617148e890b10492346409b8d5a8b8b043c08690cb01b6386c0d4841f237a120c0a780b3045611a4607848f9b8204dc6ca410f8352107c865803501b614a4297806b00d2019403384f70ce646f470d8483021e053c059822b237a11a460781371b3906a686588e9011104de2e38804806b00d40d4806b0886123a01ac1a907c6009c60780db0ce600d420f8441087634ec6a28d330d6616e409b8d83004a010c0228d1f1a4e1e1c6a885d10b8a217423e86131a9a178c31891ab0d8a35522e2d11f0f7e45dc6d28469045602e209bc43b1a6611046a285b91a761acc20f8d2b0bce456c8a28d1d10b6214424d80711a56179c20f814d029635341e9824f00be06ec2078d2305ba04da01ac5c5004e19cc06d82c7035200d46f28d44806b19cc2e485f90d8200d431146c18b9219cc0038e170086347c8f88d230a6614a425290b10faa04ec69745c5804e19cc0d483e301b60d7c1b685c51a8a17248f88d230d8201c48ae90b11aaa360c3ea8dc9008634bc6ef8d271a3e0b446cb46c18a6614a470b84a48b8b009c06d86731a760b1c69981a9181e182435985c50b72001c6d8885d08fa184c6a685e3227613a46aa45c58ce60f8c60780db1b0636aa0d4c6c1004e06a42e280db0ce60b1c7008d330b7234dc2f28c0f0a6614a469d858f10b6460424f84a110c237ac6954db18f7e447c2dc8025008601141f78d1f249a349a6d5c0351c36084c56d45c58b8a009c6a286c1835214cc2948da1091f48d408641a98b8a303c2998529083e1b0422490cb03523a142478e37094235ee29985291bd6127a247cd7b029e052c03190b91b56123c0684d7b80d2019471b90b91b5506a66bd80db029e384c0d44d7b8352107c60785330a5235ec6d0c065094136767318e27217236726bdc14f016a11a4059822b0a6614a4290852f029635ec2dc88051c12000c2f2858f10b636548e890cf1bb2127a6bdc5330a52052c7318e671c0a179435985bb0c26216c6e090cf23a2389c130849e9ab7398c4048e269a3314cc29485210a5e38246fe880980c63682402c0391a311e1e7d582b3257d1b062e2867301b6014c22945c581b614cc29485c50d6e127a2e2c027101211342238d331a6e107c06d85c9181e1e1c69586c10c6217d42e286250412349c01c90cf0f7a1ff46d28ddd209117162fa80db0c62009c22684471a6619cc20f8c0f029e20142e2823b008a02ca402c6730b921894107823b0e8e19c23c3c027101211342238d330ce6107c06d85c9181e37244028787248e17166978d27007205341af836d05a635442e287c310063eac96e8d1e8f0f036c2e48787100b17ec71d4787889a009c2238d3301b619cc6e48d27083e17246078d5b0e8e35ec40287871b4a08ac6e24d7b80724124234924a9ab734bc6aa87251aa1202606d85c910124cdc06d8e170a6614a46bd8d5b1b61370673380dd1b39365600180dd1b2936c60138c0f01b619cc16386c09b4b00e42e3917c9af7303c01380db021a0b1c6bd803b0d8135ee06d88090b9223b43114d5b80ca12a2404c0db0d6e3702360cd371a7635346998d2b084240d201ac14f016600a633280b4804f036c01a8027083e385c0148dc086cf01c48584027804e36c4014c36707c6360c01490b11b4900a60388da4804f00d4404802700521b0471f8d5b246e35ea360c0db06ce2024015802d1c561b047024e2b81b60d9c70dc14f1c2708ec059480990123b126e4c1ff1c452026339840501b600d42e485290c621adc6e4866f0ce211a411d88090dde37ac0728e2f1c36394a6f5c14f0296098403780d09b4b03946d2480980f220226e4c3670ce6036c0a780b50cda02ca6dec017236934668c2911322f9) (q (ReplayFast.packedGroup 6 0x7340e794190e6e1ce439d85b11de61dcaa0cd0d92772053c0138673004618fc0588fce8d0f5034654922307620a743438a75061a5084a0c8be0a8431bdc10f910304ca1d6c05f8e591a29506610d827915fd50560369172a183087c1329103017e19ec8608d86a4475034654821b0d0e29d478f83b3043e31cc9118d150ee61bfc72c80bf0d2209aa911caff0ece488a94fc1a51a4d1a3e033929e8d0f503465483b50296086c4f289e3072a1a3c14e93c71e3e087c86c87370e721dcc77986870b62073c133468f84363c7c3479246a82701a49305247843e44bc3b946879de61a1c34582571d6d1a3e57f8f1f043e1a3c911c2911a213c7e57f87d184f22f8210dc21b02e9095e39c92a884370664a068ca913ca278c1ca814b076a3c7c14e8e7705a24f1c91187730436083c10c81cb0c3a1af42d891650d8a48cc187421b9a2a278c4f2814b0ee64fec5f083ad03320e5414e82d101f2072473b803d0112188410881b10396506410d91bb023e0c3c67e86c5248e151438b9165238615b4050902d02de054c33d80bf0f4e1f4412b522382961cdc3b390d928253c7e78f832718e53c7ea06814b1e3e488c3b98737282a43645f05223a81a32a41da8f1f0332488c10c8621199a142c03f8f18a447278c4f2814b053a07240cc839505a203e473b86d300f200f404486210422072ca0c91bb023e0c3c37b872b24460522a0cc23f06ee1ce49a1541599521d9ca0c4f1f99520ed41ca814b033227944f194151e3e087c11f87731de619546ce541d8e7216c282fc0bd0b893c7e68a8c73033208ac1558be128261bfca0e905f04323c7c310807f1999417e82f86bb040a41cc127904ea0bf40a40ed821120de0fb42dd905f03221efc42e858f20c950760cc941d283f0864a0d8210a83b066430b86bd0e321b14693541b80d24732a0cc27f1a213e7e0348f9ea82b32a41da8395029606644f287370ece504c10f90d7047e43a415094150076010c10782d705e6505e0679128a82b087c8748737277227944f1869f1a55504e688827f17c1504601e82d6a36b19f48da90c1a1824d7a0e4c1250391503e37f8752a81b0f140be540b8aba3a22a04d1ef2061501e10f912ea80b0efc86b4ef38cbe3bca897c3bf225d1a3e1df868f262a4992a01c11505dd50060328fa0a7ff15848b8538380e64e0a9fec52309ed4fee1dc821f072a066419d81c3047e440c35b8210a7f30e7418f83c8a54743543ff80f9254521d62b983c310e94fde14f80eb05a14fd61b582d8a7e70e043a053f18e261d72897c691225d4d5e37f935684a7094c3a953ef8aa24ab29f6c5691c2545960cc82408d371a6c8b253eb896633829f4c74d273e4f9e11392b0a7cb49c427b53e3881e11429f0c74921c64e7a9efc79b24ca181413353dd833e0b4298ac3c10d36099c302914c90eb21d498a914ca7b71d1c16b5113843e444a9ecd25f09154f5e1bf87d4a64b2a740608a06a2271a4499283c10f364944881489fa226227a9eac40f0945105e20b84fa9b570d8c1b58daaa7a737ac9e8d0c102c14f3e2b88691019e49f29e6c18d255d2b9657e90af15c944f69af913d1b0d4f2e0508c0ea663146499852bf8d3e4afa9e4d0c70f520e542a587451a3e1d0c97fc36b25fd4f1e39d822306ed4f062b4927ca36b15848da53bf8cf61afa9dec2a105a14eee1ca837705a2068c8dd532da05e2c5a1aac0cb26590bb62a5874284a70d5412982eca41f0eac0b140cd819a483a9dcc14d053e435a9dbc54b071a4ecc0aa52e181924b829dac713061d4ba636e92e8a19703041d590caa6534d9499453b3a1fe1ffa9cbc1a3237d4e1e37582d2a6bb01cc0ea533d8dd60b526b1c3a1066a358c6ad53378992457a160c39506d60b0411e5335898e14d2996c0c5004521d68e5887500de1aa298acfa310ea01cc0b7530b82320512982c29304fa2f7a97ec36b06ba0dc492652ef86d60d7416952e18186008a96fc3e527794b6e15086d0a5830b4c16a80490355277e4ef89e10b614afe1e0912aa563119431e52af853e008a954c39521ae43e415085b091d30e2c2a588e9205d2b361418acca5471b4c16c51398e2244e293bc225004507160e280c904d149c6295849ea4cb099c91f826a84df08941374d498a4214cc6a4848ca4b3011c22b524da1f249941bb524b808a478a91fc06f24c148de1468287150d488e3d28880a40b09e456651dda6560bc28edc2a106ed46d606081629f233e4416c517f86ee43e411185b0a07b0f9481e42bd872a0af28bbc07310e945be3ea8ae4a2d700640995169851a09f454e51678d9616c286ec21f072a009c86e823ca2bb026c114515b8346090215ec23f057a0dda8a6c57307861d728a5c69b0b6144e638585b0a24f0e7487651138ff20f22865c55f02c542e61dd8376a167088c31e411b8236157c0b050b1872a066469b82d8a15f191c9ae504981424ab281dc1a1043140be2a59380a04b0fcc2ee4fab904a152c87f93809f230dac1224f5d8d0a1a242d84f418ad21292779c395034a3b2e10f823e9d8b103c27d4eb78d0e1a2c2d84ea78842140a750c73322d1043e213810e9aff179c6bf42b787060ada2c7c5e50b1d3a762168f5c9d3310b48ad4e89875a4cd26d8c45f1b61057e2af815e9d0b15449cb4e7f870a4bf273bc395262939be0f790b29cd7) (ReplayFast.packedGroup 6 0x5ac58b838b25ee2f3aa32c56d02dd468e8d1817ca8c7474400391e2a8bb434c3ff51a3a34605aca2e91a302d62c5c3b6946185162f7aa2fc0ff267d468e8d182750da605ac5bd87ff11221e3c6f28b68a8bb1db4a2dc27f04ea2de29d9d3b3205d468e369816b17c24ecc996409d8a62027423291a29437029c50d5459894a1a242d893b128ab175c2434a9d953a09d413c8a86953b2a741418b16a8a715cc87154358a2220a426754018bea50d29e5d0eb079135ee25e855f1af54d5e9e892e3a5c605228b4c54522d148168e88007237d46d62a2837f22d303fc0aa507380ca01a4132416b82d605f2837c57121c52f8e1b582c3047d0af637f872a83cb45a4902416b82d60e540f2833f03320af41d9821f263243a411f82a10cd219b43a382d72406463c1358265003a358215ec39502d6079419f81990eda1cd415e876317c60a7473b82d126321b9c37487490e8e0dc40c58223048248cca27830f039616c44ef8717124e27a487183ad0ada46d445b4be382d60e540f2833f057a1d8c0cc876d0e6a203c87c906f0cd2195c33687471cee4bbc16b82a121d2010c901918f002200742d8935728ae47342fd93cb17c62f7c68983270dfe41cc1288fc0a0df05ac39a839503ca0af419f880f21f21d8c0cc876d1a6e349c12082d1278e1b9c37480a101f2010c0838021002616c49ab9457239a17ec83793cb974209fc638506f843201e49e58be3a0de09fc5f1506f864e1bfc83786ab20e54f2e67d83270a8a05249718152a6af08441078619011107961eb81e4a4cb0e949ab4f99a06250040434a0781fe4382343c4031106011c11e41e582d61cd41ca868707661d8c40790d721f2436414b81e516022afc37f83270752281c7cc867b0ea6226c3f182ef11db04442e241e582d60e5434383b30ec61db410f873503ca063415088ed02ea3e64130860124c2005c039945502de358428c93cb047d3e661ca83b30e6a4ee410f912924ca168c7cc53cb85420e540d282c31ac21d32476c21f04ca033c4764f99a5c2068c11e823f0162480c9ed48ed9f324304a294521872a068c78f41e5a772087c1ca8377004e19cc31f8fcf047e02c40c381a50a4207949e58d2e83cb440c8c581e48a43148403488ed24c11486013863f0a42053c10f826500ca4e8401153bb801e0084083468782d61a1c3b693bb15394876934803d24391a1e343816aa8af180435046878eda1a1a9e5c5fb2795505e2b083af053a0c34a2793d38dee04449e953d18152054a343c2790d0d4c561c687d4a56307cc0fb81e12099491e33d935ea47f1bf472c50d5871a43523e8c411094505ae0be816b057b0ed40ba4257a6864ac42d8416b82d605f210dc3af0ac24f449af416b82ea05ac3e8821b067e0ce412b8601282d095e0a5821f259a48fc930926502de005ca2a82570a4e18c415e421b843605d2723c6fd18d134be7238d4503ea34ba7ccc29114e5095e12b91aa8437086c7cc9246a5a701f419b8d30a48f05ac3e892470296087c39b931521b24b4c91f80730d511f463e881749e57108c7955455800e00441ca81a5047e08f433580b4a8a70a4468950c1875e4302a28c49b09f5513e14e830a8fa305ac10f87d0a89b0f5c0be4a07940e21a455f544b80fe051a0b5c16b02f94a8e1c692a282d70f5c0b55449a2e60ddaa23c63f181f0e342a58c0ea88b1bfc43e54438f5651063d08144a87f4ecc68f4029805208f20b5c16b02f948169028baea86f0d547d0416b84363e640b58174a85f34c40fa8d46a797236431251138d76128a46cc395285d1a1e1488bde82d72364343829d222623641ca8687053a052c284807302ce05ac08f81d50b42168c2ca860127960ddc8dd81a3270d4f2e29884a8a77709fc13c8afc91b3086c46c8f9983320e541c68f991cee0b4436980f90ffe43fc86a4f998a960e341b58d3721d218fc9e54a2580ce04b246cc21b144a0a7418588d9153a044414e839500fa1d143cf8ae5866e051a46cca25043605d414e830b061a052c08f8129024a09e41ca829d278e236c46c8af50e8a22648b78b010e6e1d9c89c837727762b940d2866b2376010c1204a25843628947cc54358bee1d72992d17323a2090a7cccf99153a2e84191838d05222f7c3b38be30dfe4ba45e74f99872a09fc13c8afd157e1d9c1d28b01064e1bfc7cc8f0701ca412a7ccc38d0e62092c127875311321d1414b8782944b50dca1a806700ca4c9454e8ba1144a0c8c08a8f9901ba402a992c279157e4c945038115064e3e62a1ec6ff1cb150ee20794398ad2127aa1bd43500ce5002a1ac39524d2494c04381a305a250ce1b5823ca7cb15a49f254318ada1c6aa17c1a50b960b4aa16c54b1bca03fc9e4542b8c0a01bc0ea542980ca509404354278bee1c6299fc38d21aa1ec499f542580120342a11c7b9113a37aaa10c3ab23694f2699090e0a2df0eb498f4ae5871a45bc87f8ae4a4471f7c3d35113861e18140ea806f1f411a1e0e8936500e63e821e5c38d2791086ea068ca904360f2c343940d1952086c19f833918e62bfc18b922314ea04541d382911a22444c68a90c127fe1bfc0d891dca8331f8c17852238d0e087ca068ca904360cfc57f8291225e344278fc03b04791f4606782648d0f5034654821b067e3c7a10dc21b15fe27944f1940d1952488c1d886870fa2))))) (q (q (q (ReplayFast.packedGroup 6 0x7143b181b7038a05ac08f81c685870d2c3aa40d39f8a3dec0698f3084df02f46c8411f853a05d409283970766203c55f873521f22cec7c182c31bbe070c0b38129023e09bc1864f83872e003c9cf8b7d85aa01241694b3b853a073ca27830d02ce17f413442c3872e0a7482f8d90838f3e0c0e2880f282e06dc1d9816b02ea071c161836b05420a7c59d874b072e1cd487c80cf0ae2099413590e31ac2199c0d085c901720b5c10c803d16f92cee0ba83970e9a154405c948d1676033c7a280dd1ee12ceea1f828b16750b0e0e381c5036e0e5c161474981be05220e3c1c5036e0ecc3a38749249a0dac1cb873521f215c487181c6a49b07143a486e90dce0e5c39a924d036d2cee1938b3aa87f0c9c638524da1f2033c2b890e3287e49327c1d4171f0551160088007016d4fa600e800f0165071e1cb874d0dd21b9c5438267038e4fa2a1fca8715d950c62b083af02c1361e1d78d86a82f1db40e2535781fe15149ab5289819e1a4494453fd8c2a104422953bd9b2200fc1685277879243149ff426f84de16bc2d2871684df09bc38b85ad24ee476a137c5a30bfa09bc01153ad8ada103c06786eea74715cc067845f0d3e12929a7c41508a94c36369930ca68f103c995c56927f94b0606792c0838b07140be4acd959a2d2a981c67b017e09a2960c69104d14a269448268838b0f5c0e252438c9a23a2092c125268d45e62e88670a04b08949885019831606241334f8382d6525a7b4d32b05d53d2e9af83af0ac24c0a6c8c2d128f606aa5bec0cd04ca4c449a74aed838e09a23acc7070eb12afe39d9242950f1a5c34e85b094374f748f149058b3e19c2161c2d505a6012482f4253824a047c0114227819e1714a49807304c907160be81b702d60e3c0e2829d044e525c6ef82530516527436982d505a6012405e425387660a740e1830d1bbe0e3c48287730e6e1d6c38587110e26099c13492fd02ce0684a3d8e2f041d089e0e2829d071e06dc1d9876704a60a0c16189e313ca2bfc68a81c31bbe505c53a82270392059c08f82d505a634fc024927685870e3c0db83b3053a05d411382d505a6012454382c314352a1e1c7829d05a60b5402481b729360b0e05e8dde844f1b4ca4d81c31bbe089c186812923ed094e14e81b707660e3c0b58b7b16fa1d1444c81750586094c6ef8227025219ec41c8b7084a705ac5bd838d150e0cdc12942c38dee1bf4187812916e1089e6ef816726fd07160e282270516527468886dd19f5089e0db81c50ee61a7c0b58b7b071a071459d877302ea453419386f704a507160db82c3014e1a441618283044e06dc3b390190ce605ac0ba80cf07660e3c9d6826b04d24e8c1b5837325de0b540248abf038a071c0d08aed0b5a27a44b18719064e1bfc7bb4aed8046493407580ef02de50c43684abf96022afc96086ff064e16642ca87191eed286e36e8aec858705ac3b38a1b291e2dea113c38f036e0ecc3b390190ce61b4c50d949f044e1ae48ea8349046208cc7b48d911f060b0c06e837704ba3d2a113c1b702d605d411393cf2919089e0db81752032033c0db83b30da61d9c50d82832936527c9d6826b04d2089c0e390250b3217440d08719069208c47b45025a04a279463985b1064e1b147bb50258da64eca50dc1b702d650fc06a948d29324f3c50d5019871e06dc1d9816b014240643b39497277a409436993dd23c61a7c1355025a87e0a2ca4e501982d602e41c781b7076640649ee91e3016652549d6801d029e08949d191db0ee61aec35c8eb7034240948bc51db8e72476a9eec043008a0b5a80cc0a1071e06dc0b586d3288a50fc145949d277a528480c53bd86d60894059804327b9406605c838f076651f410c820f0d7a185c30e86bb031209ac80c91e3001e010c9de85b0a8fb0ecc1c78187058617640cf91e3016609ac00e814f28fa3adaa50c3b30076478c05986912745527e9d98c730dfe3452a4ed3b31a2150fea1f8b7aa88b05aca228a8729374ecc57f544585060cdc5bd8b7d288a2ceaa4ccb7d287a2ceaa4bd497150e0a2c57e549785060a445bc5493a92609aaa4ad1e30166004411293a329270994a48c60124c1523e36e8b68a91b029c0548b5e8c73026c31c548ba4a600ec00880b2953b0f0c2b9875d0d5213cc25141b7836e05ac0be833f15395226362862b0dd54ed61e1812927694bb638092eca90f20d426c5485898614d2a20d4410f6d520e16a947b290345d437553138da603e487049af894a128c2329312935b26b44d78022a8ff15743838ddd097a046499d547d8e720ddaa3dc2d10bb20b52a3cc6f709fd51de1dd830ca8eb15c4251849f02da0272a39c0750265516622f84a50d0a51620e4c3bb039142e614e90b8a8e30b4c2ea92c0a8db084410c8069226d51ae024945b81de041a58bc551162d06de0db817c962f19843a641b782d606dca2d8b16a8c300640835345a63e22743dc8d5aa65b42fc6f54b1782d62c5ca3081b78eda06da8d1c129289d06de0be816b265a468ca2d41b5836e06d49a251a3a65a05ac8d1827516f5468e9968275071e468ca35829d28da0b52a37c33700fa0522a36c0f902d64cfc5b4546b82d62ceca35876716f951ae193816b071a1bfc129d2e916d107061d290bf0fbe094c0e0546780ca021a996c16b17c24cb43d8889328cd51a602391e2a8cf) (ReplayFast.packedGroup 6 0x2741b38575125a114caa0829e925b02741b385750c360a7e0be838f0eda0f5c6c8892d02ea041c067829f28e94ac64628287119502761b3952d013a0e540d192b108a6011c025823d06d60b442ba86bf0cc64ea2958c09d03460e542ba952d06ce146435e8615048208fc021836b04460b4495893a987ae1dda136d45f19bd02762ba8367013a114c1fb804b009a05f41c7876d04d902761b385752a5a1af430a861b013a4cd60678174813b003400785190012052c2b8849f216e16c415092b10eee0e3c1da809ca563003400791f5872e4e7c3a645198a325482787cf0f0ab215ec42290c727261ffc5454f0f960e4ecc5464f078ab23532780caeb273a2aea6c8c1ab1b213b7e9588edf03c607d47834edfa5623c3c0ef8f1a9dbb3b7c0718edd0e4e3b5a6eac551090d214e14f93348cc316646ea465b8cb619842014367881e10440388499092a0f8c2ba817d02ea203c1c7876d07ae0f3c062816724124e1c1b386bf08ae174c42c8853279a100c81693b122ea51c242cc00b2752012c0268553266a0b421b3c0cf0a124e1c90480c5081e10440388499092a0f8c20f86bd0c36497ca4093cd286e0d9c28f8553255e11a424591e3045608dc8fa885901ca000c09b907a90b33c9409b8f0086cf4e1c24c849507c6520c077836710b25072a40c00b27ba4f642a9933529060124a40533586de0a8499a554f82f6033ca8a51f5a3ea3c340ee8f00a3eb07b40f0901e9b2336448fa82d6aa9b44bca8a426d87ae09b416b554ba39613d2a9fc1872a7d5526143827d11cd02ee59d80baaa8f0a741de830a90d716544355545848208fc8e1836b1675550e59d80b48ebb01bc3ae40098012001c0684df9815237e2aa0c5d30d7d45fe1ca917ea7b34f6435f5481a9020b4aa9fc189041d4ff69fe9136a653423484d842b1e611d762b7932924de0ef43ae52fb872a4bea17ac2f5093d54f62e983faaa770d8c1ac82d8aa7300f416c47b38ab61ecc0b050418e6e0a7482055378aae15eaa9ac5d70dd554ce100850508ad54c61b5835d05b1168620e85a1098d0d9e1b3908a89df13bc845552f80da01bca27552d8ece54ae2ba817caa4b14f49f95515aa2a5492a94c4b519714abe87c92af06ed549e06c80dd1e615496a92827904ea29f2a92cb0d05062a4a82ac251049a41529eecb3b27ba47d42e885cb0d7d548e2d085950dd54e1e0c3818d270d548628e849ea70f16bc2ce9386aa3f348c1c090ec8bd70eac2f5551d89622b52a8dc53d0a7614e466e55199f7a036478c5517904615faa8ac28704fa0a3453d550b80fe12d421a533da8f64cf2a83cb0d07162eca8b5c01122d5537e0a5950702dd47668c585f523b10bbe0a2879d0f3e1f7c3d482ef069a45a2176c38d0f52431c68f82ed0142537aa6ec1172882356a8a5c6e322955326a6e94c91865537636f94dca9cf539ca8585b0a84b0194a128088aa2717643795507aa0e0ddaa88c2fd0685541e1819506aa1f00ec8df550d8032004c0685167a1c6459c29a550b9b7a007406855098936113aa83c0f12a0b1b3415452f1a5e21cb2a81c07322691d661d48758a65b4cb49345501819e05eaa7fc1290b89070639981c0a9fb0e043a154fb898214d2a22d44524694636301918ca9f31bdc39554038fc6500aa7bd3ff0f6e1f8c37f940385320c64a01546d8b2a1754a365345875e4d12a7ac31905714f4e1dc81c3075e15846ef93d30619441e8838631297153cea3e93af05e1536e0cd94daa9e30e641bb54ef8bae1bc2a76c19d042153ae11e863129d31754337514b870a452ca4654e78036005406854e58e021caaa71c31905dd538637190e0a9bf18fc12054dd8dba3082887d10f1cfd50fe1c6943ea9b702c411e46cf8d9e130c15454d9873219b47c18246a27b0ecc1c8913ca4ef0ebc93b54d783860ee486054d583860ee488154d381523382a68c739054e0ddaa67c019001602d2a66c0190169532e33d8750a9931b8c67e42b586320ad2a63c21f019e34fa3acc55d0eb153162078454a987523487f8e36a9830ca49e58e7ea97f061c0c48210a297040c8a554bd833602c412054bb807602d2a5cc5950d4152de08c949ca96b0a8c18754b38c3a1afaa58c7330dfe0702a57c3a3295b0cac1e454ab91324c7a9f8d10f02a11b861de93f08db31b643708592a953040c37182b8a94f17e42d854a58aa2198495654a3897a1332a4fc0fd0662527aa50c6cd21f5527e0848f50a6e70ee40e1833d293e1ee444e8deb26be1bdc33d9372a93f0cf41d785611b0e058405f811126ff34fc1b58dde8c731a449bf425d84ba18e2074c1c301d24ddc0b38d3ea93b0ea438391c91bb90d5e1168356a9370734132549985fe0992a4bc0450b9e06b289ec21f21fa22643da913ca92b152c89890eea91f152c73f548d870a15140818154a20b152c0819104a8fb0e741e450fd871a152c3d490c721f944f61d7913ca87f4c5487f90ae82370e9c08d50fd9a3e43f43a15417843e089e1df8226a5670134959532d80260412963c6c901e21712926c5cb0dd9452e88782b8a26322443c78e7ea0bf002c00980869f07090c11f8045258d391e0f781ed1e352cee022804305a11a562548e4718e912a637f87011a11071e99687f0838b0efc89841b78d2a452a0b5c6330951047e0be816b282e047c19f9496823f)) (q (ReplayFast.packedGroup 6 0x3ed41278fcaa72f15642ad8a0ca6470e249ec53079c0a2cc297cd3cb02ad4b7e29384a0813b027481945eb818217aa92ec3a11ab5492e3d48d1f01420e54121836b0e89461e1d09186a41f030490751f1a62a2e0a8e2d53f0c4d3b6606c80d501ba3b628adc5270a62129276ac56909ed123e24792ee8eef03940718ed480eb01d420e46e98022001c05944978c0e16c21ffc04707fd09763748ee701be3d2207bcf410839027604e91c50aea142a04ec4970d7609742ba952d013a471407b86b90ae2482437784531106456a07bc3950d723c3c34286890ae2052c1eb871f0eee03dc9049002a38b027428ed5270fa2039477342578b62088c12b44978aea125c285851ca2b70e54aa2451d813a128c04e857124fa54ac3b683b507ae097424b8fa12252127428e86c11dbe4ea43e8d5271f89147603a8395270e15c493e92df0d7a4074252812108ce008caa8915a892f02742ba84a3241215d4a96809d04ba15c493e87d1094a1474298846508ce47141eb876d072a125a8e2c3950ae2052c3bb86631e1e03da81dc59508391ba606a80d91db5097604e857504ba40ec04e825d0d7215c493e86e8a0771ae490484a29f9b0e5c3a64fc9a60e22727ced32310853b7613a8b509c3709f41438b1c94371f1c89281d290b3119c250449d87da3654709425daaa6052c04e952d0aea0974a9f849d0d761a443448685042e086481d819f10b20e3c3b683b51f4201cc05e9137053a365499e850523b63e746c848598ae2052c3bb871f27c203dc28d900307c601dc8d5925d23964b6a24ed55304ba54fc2b8814b013a54b42ba927d094a128c35f851d0a62119423385f901ee1ddc1c79209092f55446c840f7872e03da12ed5530ae2052c04e857504ba1aec3488685092e0e3c3b683b5270e3e8424e850b241214142508453024e04841f284670452008c8ed83f71eb912762b88575093a1ba4377862d2a32549c7e487271f991ba605c8d90893b15c40a5845708aa386c249840f08264fdc42c8133053a09ba24bca1b04bb15c404e84a509461afc28e853108ca09741da857124fa02e435f84a31f4247c46c8425d8bf215c40a5952d0aea1ddc1cb874d27c2062caa640f7a7c21d3204ec09d2a5a1ae435d86910d121a1412e952b0eda0f5c3608f67093a126c24b8575079e05d476f86c1072a3c3c2ba814b018a059c76e80f70a164f749949053211a41848e2901081ef513c0a5853f0aea115422995570a0a0f841fa873905421304a1b84ff0a6a03dc37b848101f21ba276ec3951dba154c97c836b06e614d4a41946b04813c3e0c3951c9dbb0e5411f93970485286e348951484bb15d40ba952b0eda554c1c79387079e027412e86850d12126c35d86b92a5a052c0b391db1dba555c92582190aea142c29f8f671dbe3c3c3698a1b1b21555e22983e107e616c276ec09d04ba476caa99387093a125c34886bb2a5a15d42a98edd042e08640d08fa31eba0a749dd94829dbb3d9ca2790fb1db955564418452aaa70f5ca95542f87463a82a0ec5270a62127a9eec4b501ca3c6477c8f0d238a3cb29ecc38d169d42e61f682169dbb02e476e857f108a1ea485c4edd81ca3b7297cc0b503464be459d520b886639ba85cd51b217250745409315151542e6141827916172c2c9ce8b1c91b310c483d4653829642e20bcd42f03e607dc72a409d82f202742ba952b0ca61db41e783d702ea40b422f83950ae2033c06280cb02ce40f424f88d903321874107920b07d9236681685f90cca0e549ec862727ba4f3446c4653a06605e4a95876d07ae027406283952aa215d428586531a9955469ee80b4aa9f011c200553386fe055aa90cf31202204e47f7551d831608faa73c53b0a722f02925d0992496122aa40cf31202204f483054758c7e009aa38c6072761507613a8aa124862a5a938d27109fd4ea625a951ca4170a74a27830f03fe1f74169417982f215d40be838f0eda482c9ee91e28ca715d42858652a4c7185c89b520b813a142c6c8506f8ba2482c33b4d918ca6353679880df1ef5196e2e585cf05a5194e072849981c63b6a0bcc57502f20cfc0be417987ae15d4aa7409daa5a15d404e862102f2066435f82190cc60cfc3bb43678152325214fd1190e8105e604e86210aea05e422984552a560cfc10c888308be50ec2824179813a188435f863f004e15d41f1841102f20e3c19f953f042e0a7c32993b106ce476c12c915c86cf0ec41d983ec853f0cfc10c888324c505e62ba952d013a188435f84950932103c0bc87770cb6498a0bcc63f004e067c10c8213067e54cc3bb804b072e1d2c3a3885305b102761b3809d053e05e422986bf205a40820bcc1790eda0a7c04e83672a5a1af430a861b0aea0f5c1e78175072a4e1c29f8571019e03140658167207a127c85b93cd03aa008c295845f0b62513c07b91bf238603e416792db0dee1ba637485591a9a15ec1d683a9108a1d145d146e98dd22c1c99f8af28dd301f419b85199dae038c78b4179853e0e5404e83670a3254b42ba87770cc61d343748d9108a6100c22f8179093d36462ba952d0eee0e5433185190e9a1b9c374871f0c2a2f8c6c8906f012a48a405a506f872a090c962836506e2088c8bf906f29cd36461ca83e10806117c24f852922fe0d9411f818704ad2f8e1ca8be2925b14ec29c89a6853f) (q (ReplayFast.packedGroup 6 0xc2c4ca8409143e257c6ab8e93084a39f24afc73712be0b841748de2943f34b471684251c512656310887e92bf25cc37e895e90ff1cd439b858d0ee5212e7128de31c962134730472186de0da41858e511c6a0f8c293852d09fe37b439b82df12e6257c37e8eb48813149c29683e309fe0dbc1b4830b0e6e255c4ca89a10e0e398472282df1bf5075e6a18e83084a39b20d0c7390e6e509a030ce6d085a3a5a02fc1a100be107c0309099037506f61278b9e837706ec213842d1cc906ee74084231cd1068602f81a1083e00fc8bd41a1841607f471c82071caa37c416f836906e6076c01f805f083e0184743836f0616212c95582651b5a0934293816f143e1f3440685f300c64782030c06b00be107c95d405f840e07f410581db06d20dbc912885100c2395471c805f1be206ec74381a103ae110c761830d17324f720ddc061041648940fe90cf1c71068610580611d55017e02f884b05be20f474381b92ada3af2030d2252302214410381db034201842f381bb1bda4b3c72841bb9c4e179c0de8de31b2610246fd82e110de06ec6f4824f093637d2204c1d710c237a20dec5e7259e480473081d710c2392a030c1fd034248948c08de1037a55bc7168061081106f60fe803f1c6a01ac6df41a183b607f4103920710ba447c0de85df0bce0684ab741bd83b6489442887390e6e21fc7ac8e27037a06fc12482dd1b6e429430184f30e4142968c081db10a220f40df82dd037a092471385310e72149c28f87370a5a429439085fd0f8a451a852c4d508161f146d14db785ba081c6db87c51b3536de0ed922510a246dc3e28db69eb321fc0fe922523023d642048e2c9eb307f41038e251eb2559a6dfc443011106860fe83e3007e1cec39c81872ae616c471485d90342390c71991d31b7d3d660eb8e3490ff076c0fe922510a21ce439b90a51eb2180c0eb84f30e420b7471a8e270376092443f8da89eb3429400081db03fa081c912920710ba447c428918300c655dcabc957b049e3a342fe95731cca37bcab4846924563d647458d75047647eaabdc1db03760b743e2557986e61ce41b487370492099c0dd85fd05ba1c842768e82a30707f4852820b244a46041b983692306099c033803f011217f4ab98e2d00ba366439c87372a1255d62768716a30738b402e8d99230621fa852c1fd040e48948c08851214a55d4abb8e2d00ba3662abbce2700c6368aabad57703b655d4124957900c606ec1708e92aaf30dbc1b4830d1c5a059c098918389aa460aabac36f06d255d2abbce4b00c63892ab4ce3100c63a02852c1fd040e489442890a52ad2389c6db87271b3542961b7836903fa081c1868373214a1f12abac30d0f8955c63938e50a44b216c10381fd0416076c9038e551c7255c47439225041607f40ed820710b6481c71c95711d0e20241058ec32ae23a1c0fe8e3903b61ce439b824f1d7a442416e90faaae71cec39c818707c2176c2d85571841655c476181d71d5555c610581fd040e0f8c72a873b0e720da41b781870dee0c345cc85b10bb21c9475f556d849a126c6d64b999c720b841b983690bfe099c75e824f173255962218eaaa40f1cec29883750a4e147c0c3956507c655b42ed918d240d55b6ab68e251c92179c8a286b31c9d55b61f1873b0a621ce41ba85270a3e061cab6918d0b6217fcab887271cf955c623e87271da155b62ea85d92ad6179c3948e42aad7222c3948ec8aacb5594ab5956f2ada0924ab88e2d1c5216e42c78e30aae3202473291450d663a02ab6d56f2ada392c72485b90b1e393aab7c5e50bce38b2ab6c73b0e6e222cab685fd0d421a8c8a28dcf1ce955b63938e7d1d2616e42c78ea8aad71cec39c818707c2176c2d885fd240d55a671295678e4e3912903d5671ca2398490387231cb9559e39495670e4e3ad2ab3d2070e4e3b4aab2d5651c963a3423e87291cca3a3c9038e82aacb559472d87291d9e559c73c92071d61559e2dc858f1d4555962f286ab08fa184c2db9565206a38a2ab2d0351c86481c71a55638b7216dc73d408b80d208040455561840e023a8bec23122f900d602d81e3049a00d27b1c2311ec5359e25786471acd103603084d70819557e210846d0b7e10240009184806b179c01a549986d65262aaec0ff288645a2427c3a30a7a213aaadc67d1d41556607f90d52aa3446c6cb554d822a45c418c94409113171c44451b18be646c2433c4730066219c42a41978072065aaa2c7a921a9227e44f9340aa4f12d42588cb6911322241f8551da71a054a1e8c5390aae0f4487054b7822a0e9c3d94f91872a06647c85245a1aa49140b053f3853252da427c3811b823c1c422884f218e1fe49f98725079136ae1508a871b5554661d7931ea95b0deca5653639c6e1b949b148fb80de23eaa68d25f245103de07b84a2943750ac50d5483875a3c1aa38c5390a7a2bc29f3c33d01d14f462a493d0a2570efc8954e9983c63a62991c37f26454eae1c293aaa04b031c81246978d2e4f9aa35c371004e18fc1af8242a7ef00ac0014d2ba03234aa9bdc56926f54e162b09384912b157444a47ed87521fb298cc3952631359e29e8d66972f0ea45cb52f986fe4be29f0c14d29a14a7e2e5929e9f3b15647ce857aa7bb13ac03a42f58ad20bd29ecc3a3073e0e745d2505587c60624a384fcb9e4a10b479b4fb5a0aa) (ReplayFast.packedGroup 6 0x39ea02acd4f1a5a0dcc1b4826703c6015202fc05f085a10c420f802d23e634f202fc02d00b21c846a3841f23e501660c385cf1b7d01561278a90805b06a4016805503fe3a1c0fd8e4b00be016436087390e6a1ca4a898e8e80b306a4016805901be35d402280d923c6368a0d4c18700aa092c2ec81a903f607fc74d8e4f07a71ca475242cf9caa392472e8dc30d5a4cda125c73b0e720f8c24b41a981ca0166016805503f607fc02f873b0e72061c6a38d311a720f8c30380590b6100b6016805f00aa07fc6a381fb1a621ce439a81a90e521bac6a941a980aa07fc02f802d1a8e07ec69880598bb21ca46a9402d805a01540ff840c805b015401695730c0a016439487271b263b4a02cc055005a55cc30281fb132a3982016c42b0bca01540fd81db00b2092c7248e5d0b7206a40cf8199005a45142c786a303ad00b6016885d223e37bc23480df01b235b48e78d9a8497016402a824b1d6604f46fb87271da608262768208849701540d482cf027e04f46e68db91c561c9c6ed41a98bb21ce439a86f280b301540fd80590e52392202cc1db00aa07ec21585e500b2484c0d442098e721cdc08941a98bca451439486a312bd044e302871681271ce439b830680ab015402f8d2d01ca38c202ac11310b6214402f8055012608240ed886d1aa61c8c6ab8d4303520b7417e91eb1a4906a639c8737035243ec69c92bd1a9d044e02f8055012608242f381db0e7614c41ba85270a3e061c0898d3507c2176c125886d1aa616dc39186131aae46348cf8d3c84971acc69e411380be015404982090bce044c6a98d430e721cdc3918d570496108c69c83078c0613a438b424b83b61ce439a8737228a11f43518d4f0eea0cf487d411390da0152049c2090126044c2158057060d044e049885110b61f2488f82090bce01540ed87390e6a092c08985db0a06176c1f0818707a616dc759411390da044a125c09310a2216c10485e700aa076c0c3886d04960f842ed83d30b6a16dc7478ec901be10ec1638d8c87a70f4c21992d887a71cec29883750a4e147c7408ea5231a4682125c05510da024c428885b0f92447c10481db0227558c0898433086239a2089c5e70c26044c3598e688227179c3098057005a37bc2598e8107a603640898ea28127015c10481db012610cc21581bf9c4e20f40d7cea31d02044e24d8da68127015443681db00ae08240d7883d1c4e179c0df82dd092209246bf80931d9e36d424d8e8f0f8a10246fb409380aa08240d780571afe037c42e911f10b6558c248824b03b620f471385e7037e0b741d28181062e1cd439b872312e60f640168def249e38cc37186dd0dae09f43be845b012622743a9895681271e8c0498113028935feab181db0bce184c13f849092e71ce439b8e7d21f639e24abccaf067e30ea436c7390e6a255a281c2cb0de506be02b81db107a06bc0728ea2835f0824ab980550e721cd42fe80df1afe140c436872312e6362c0d795131b19362e39c87352a263b224b9c5db0e761cd416581991d92363424186768a07082402a80570a0625ca6bfc0e51d5125ceab985fd0bfe1ce439a8e930e463a3c4abc2cb2a2521b63578d7e8e3f0f5c38f480d8bfe3a1a104c0550412017c3e6c40d1a8d1c862178e9a881b039474d405580be015410b40638e721cdc38b871909aa0b74205405580aa149c1b4836f0a5a061c2e78dbf00c6185c2fb830d081a21fc27a440d8e6a1cdc3b9877502e204c20ebc87f1d2d018e0c385cf1b7e018c390805500be1cec39c95730b62075c20647cb885e3a02206c0e51d01075e1b4836f03ae1094206830d0f960dbc1b4830d03b61cdc3e6880d0c42268437f8956901b21fc71a47cd85c225cc37e840a8f97076c72287cd0c421f2c81a8ed08f9b0c9c4ab440d83ae10940ed87390e6e1c5c38c84d509da0b7471a840ba1e246c20ebc1db0e721cdc71485f3081639f438b871909aa13b416e81d710de499c6c5440b9c5217cc0ed836906de1bdc92b82e1061a1f34406873712e6016437e840b085239a2031c40d0e42015402f81871a8e173c6df8d3900c655cc4368d3480c734b42f9806303b60dcc1b4873706de17dc2fa830d1aae099c6a791b705c2093c3e682e9101a4b42436c3e91b7e34e469687390e6e37846ab886d2aea075a436c5f300c6076c39c87370e2e21b438c4de19a7234b40ed82e1221234e42108d3c9b7f1cec39c83e3294d36de1f1918c9b27176c5ccc7390e6a1baa50fc5f9042d265639a87232a463972390c7211c9255cc2068e550c2e257e43f8e508e43017c10b805f1a621c8472584251c4a076c4af85f51329257e71281db12be265681a8e5a92bf076c35d87cb8e761cdc350824910111c8639d8739030e0f8c2068e550b9e529a206c05f0c12085a204c5e700ae216c42891810f9621ba0dec473230901561b783690616017c0ed85270a5a085c0d084090bbe185c2fa85f909fe015443f8eb480ab01541b4836f061606f4206837306d2099c39b8e2d1d1a0b84390440d86e60da41338737081a378472082e309ae0ba4637867d18d5103639b91b705c21f34406840d1bea1c8612782e9973e1bf45d241bd86e60da4133836f061638946f18e4b1cb60ba426b81bc8813061c1b783690616017c10b85cf03421cec39c95730b62085c39085270a5a0f8c27f836f06d2)))) (q (q (ReplayFast.packedGroup 6 0x1014087c53125bd018e019802d03ea07dc0f18e491a6a38a403492510351017603292948067116c02f802d006639a40318dc7259606b473885e52ac6043c6b88e231cea1ab4309885b230201749018d9e80bb017491d410f814206b4016803300c6371c9658049034e0b2408741ad8066116c39d87350b9e06f473a81ad0cdd043e7248e7b0e5239c2031c03308b61cec39a80631cea175433786b912ad018e0198e6908b6017c016873b0e721cd439b81870c7e06f473885e50b6a1ab4309885b00c6233c56e8ad515b6193453f86bf021e1f2c8d58e7d060e38a2087c05f005a1cd42ec81a50de639ea031c033037a39c42f2805f1cd210142278453021e16542ec85b71cfa0b3c0318e28859f03e49528209059e04ec6f345b7806606f473885b50bca017c73486ad0c26216c22d8405005a14c429387350e6e0c1c4ab8e291ece1282087c1bd006639c408781a9835239f2183d18110a20f6c0c0886f23621c14383877d160e1914575410f806606f473885b51cd21cec39c8187060e16c430285fd1c52043c73c4307837a00cc73885b50bca017c73486ad0c26216c22d83db005a1ce439a88e31142234c322877d0daa1bac73d41bd8066116c016873b0e721cd40c385cf035a06f473e85f70b62238c469864711bd075e2fa941c837b00b402f80330b9e06b473487370d622c1475d86ff0dfa102c71441ad880a06ae35d941c8067116c1ed805f005a1cec39c87350e6e061c0198037035a16fc0d585cf037a11b456a8ae911a6234457591850b621ff42ef85f50bee185457386a50c823b4437c877c837b06ac2e781ad0066116c02f802d030e2e6439d87390e6a3a942db84c903ae2bc446b86470b62185457741ab835a00cc01b845b00be00b439a81ab0bb20c1c2f281bd1d4a13245788ae10c8e457a0ded22b221a06f2183ce9b1d7e11b42648ae0835706b42df8033006e116c1ed805f005a1cec39c87350e6e061c0d583071d3611b457488d311a22bac8c28ae70c8216c43fe86a50bbe214475e877d235617f471c8ec30e0621ba183c1ab035a116c016830708da1ab457343078bca06b4019805f0e721cd435786d6835706b42df8033006e017c39c87350d4606ac2f2861322be2174264911f24560c1a0d5c6a3035a16fc019803708b6101402f802d0e72061c74d846d15aa234c8c28453100200fc43281ab045649ec7ae8ebc835b00cc22d805f0e761ce439a81ad1d3e175433786a30d7a3a6c2f286d7a2be1324183c6eb1d4906b6019845b00be00b43d183070dca06b42648ad711ae233475c89730dad2336016873b0e721cd40c38e230baa36042d886150cdd1b96016846f01fe2b82183c5e5060e1acc74e43078066116c3d185e500be00b40d684c915c212cc8af42dba35650720dec5e50d5a45120d6c02d1d92388c6c64033805a06b4965845b080a017c39a83071d4a00cc0de8d790dca114c16d46e5805a4b2c75287350db63a7c23981d68db7173c39d87350d7a19ba0ebcae90dba2b820dec02d25963a942e1845b00be1cec1b9873906d21cd40c38e231d3e06f42e785b703ae238c2d885fb0bea38c41338ea3049e2a820ebc73b0e72075c30a85b10dba235a2dbc73505b72b5c36e8adc837b10141ed87351d36114c2f286af15ae233456e8ad50c261b6c32290ba80670c1c0d68049005a16dc22d8e970dca00b4965804900be00cc16d8e9a8067393c74f8ea50b861794ab5885d223e00cc6bc80870022463a019c03303791b9601692cb1d4a170c39d87350baa19bc35e8e9b0dca1ae475146e580be00b46c78e3100d24a52183c1ad08b6101439d87350dca11b423783070b9e1b5c4b9866f0d6e50724b9c5cf00be00b439d8739030e25cc2d885fb0bea38f481a8ec692e7233c2268eac8daf00b424b8e2301ca352a24bc0e51a350c1e237846d005a4b2c24b8973060e1b5c0168e231cae352c09e92331be525ce0168049080a114c82f81068daf35b46c687291b01125e01692cb080a017c39a84970592175476486d70de51b960d6845b080a017c0168ad515c21b9483886d78dae114a372c45b005a1cd457486dd0dc9257e29885271b42021a372c1ad005a116c39a805f25961cec3728ebf0bca257c7648e230baa19bc6c686a31d39257e2dc85e50d5a184c42e885b223e4604aaf4957880a5072372ce5d005a234c39d873906d20dbc0c385cf0b6217ec2fb830d1c863b4c1708aba835b116c0168dcb0dca06b4570802d0e6a2ba443691968dcb00b4236846f1ba6388c6af41ad88b6372c37287390e6a1bac6e5802d06c20dbc16a81ad007e011469080e11abd1b9601683610e6a0dbc2ea85d928f6374c6eb846d15c22ba43728aaa90c31ca472847cba3021cec39c88cf0b6218144308e288f4717645cc47218e721cdc30282fb0e311bce56e8ad70dca2aa236bc03f0b6f0b2499644ed8e46354a274c1011bad125e02490568813093c54a405f883e102424b830900be13a421484251cd113a669e84211a69017e204841f092e0c2402f8d390f96399224bc41f2132116e01685310a3e12247118486881b467c69e842b1d01102620f8307805a023a0ffce6d1d06108474b41a7805a0dcc1b081a7035a1754121405f80be016420f81ff213239c20ffc05f083e426439c87371cda06a41838e7c83531c9c3918e4910da) (q (ReplayFast.packedGroup 6 0x274e8758154937b0a7419c82d4934f0e049fc499d853a0ce41d8830a9333066416b49778f4638124b6c3ad1f392476258857c8d4b03fca8e44ed923a1a9427646db87ca0f849bc44ed915a15941f183e5094216a42d186db0d42033c276876f02e513b6456856507c60f9425085a30b521b6c35080cf12ee166c312877509da230c4fd937310d225b24cac017001e46f408646db8e6e1da46ac86da92ef0f8c1f0844f123925ce0168e191d723b1c7378d84923b233c48e89770ede25ca48ec8cf07c60f942b284a1078a05cc0b385c504fa24724b9c4ed1339257e2b184f692af0ecc8ce48e38e06279246fc5c122f9235e1188da4919f003c20f80170112233a469c22f1f0d222601c8888919f0f8c1f088cf1e4a3cb42108f30919f0f8c1f088cf085210bc83b48cf87c60f8483d84252119233625c89ee916715349d048ad8aca40f2450c4311e55223e1ca819927ea43a22dac5b521a921be14e8395267115062a09314830b005c00780888307060c0c2878290db15fc400c8450f52379223ac54b08ea35ca381c7030de613b62c6858b09da3a5c74a856521c51a961f18017001e0f8422886a5089d1f2e1c78727853a0ce43a247058532538a381c4ed0afe1c0c38283e1108a1ea48638d1f1ae6028431f848a8e071c0c39388450f52431c68f84731ae51c9e276857e8e0b13b4382454181521502381c4ed0e061bcc3e580a109da1c0c37988010e4e1c7c3ff472789da1c0c379886d0e4e0f847338e690e7a168c2d686dd0aa62724871952d0ad21c5c4e989bd0dfa420a436c4ed0e061c14379480187c21cf42cd83e30b5a122c7d786eb0c7e19ec35c90811ae61dec36e888f07ae27243c690590e521ad23e5cd1f0f471ea4422857e8e4f0e342a58d67215e191c28984748e0b1c1438fd51711211c161c692f7134d1c0e1f08e691cce1b6a36bc0f921a913b6346945f09da270a356c7ab10561332346c4b10a961ab4422945f0d191ab61f087a9218e1ab2346c3e30af6156c2ac88b313a6269c94b868d097227222dbc3a3079113b6007801d09da02d41f089a7015216dc6b785850dad1bce37294c3138513b62a684ec8dcb047c4a246d787c235c436b46db8b0a1b5e2c590e28d5b347c6b980a10c7e122c6f289a68d4b188404345b788de11b460745b5a1fe35ca2c7c6d301f24eda281c91d04fe2662276c3e507c24e84244863f08b7028460743d3807649621c5d46101650dd6a30918e860f03fc55642e18b76184a16dc38b0c9214f43a1403188de00c2167c6110c162822165c1eb20c50b262dd81ef0b1d075e31894b90cdd06a60d48afd0c162b620d4c60d0c22332a048c03907dd00ce026802d1b064b52016c033005a3a5a02fc7291d6500ce019802d00be3a6a019c033088e426202fc1a7005a393c3d183d280b355c475a4055871a43b46b9402d81220394016803325660154165805f1a72354c02c81ad1a8d015602f80332ae6176c1f0802d0e7614c41ba852706d2147c1b7818701ca34e46988059049646342ff8d471a5a0c346ab82e100a9017e202873b00660f8439c85db05b6017a0d3c58d0e3d017e019957300be039420281d71a8d017e02f81a701ca34b46a781e32069069e07280332ae617f401692b31aae1c9c69882cb09d902461648033005a01344af40338066039404840338122116c01981870352173c02c8e65034e0b3c745846d283a1cec39c85f50b621aec4d842cf88b61b6a0d3c03303520164048845b0d461ac40d38e8a835300cc01681a91a7200fc4af41bd8a62149c6d041a98122116c0168187035206f41678d4b1a6a388c2ea81a70a06346c12586a30bc20c1c696450387c6024422d802d0e761ce40c38e230baa069c12585b10d46177c2ff8d891c820c1e0f18e9c859f0b3c3d183e30e7614c41ba85270a3e061c7568eb30baa1c8c8c68eb4859f01ac01f802d059d06f60d483e30122116c02f802d0e760dcc39c8369030e3ae47388d471c4617546c0824b0b6211bc71c85ff1d7a099c1279565176d06a601681bd03510b3e221808c835306a41f1873b0e72061c6a38d4f0bfe16c42ec8d53035b1c8c6ab80931a8506a604882c91a6a11b46a386a50cf618fc22d802d06e60da40d686bf178e2b9c0d4826702f201c4928886d09da355a164c02d037b00fc91741a995ce19ec1b9836904d614245e38251035106b6124824f0a1234b2048c0331d02016474d809100663a0402c8e9b07c61cec298873906ea149c28f8735030e17648c685031d521c9c72740919d4a018e3918ea901263a5a02ec069010d00ce02e803300c63a6c0488ea503ee07d40f18d3d1c9e38c495291a0812307dc0fa8d3d0122393a031c405283a01742e78033080a00b439d8739030e17d42d8800f0e761ce42fa8dbd0a62149c2508f671c6207840438d3c80bb018c019845b080a00b439d85310e72149c39b818712ae01742e785f51b7a16c400792c3035a1aec35084a11ece033c0de8e3d03c2021c6a541bd86d21cdc23689b7218222b20d6c73b0e6a1adc337405d92ae00cc01681ad01ba36b47b38e3903c201746a341ad92ae10142988527094200cc0168f67035a07dc02e8d2c835b078c01941a99b5a078c6cc41a78e761cd4a74406392ae069c01680631ce2173c39c873b0bea3d9c7148dbd0066078494a8d34834f) (ReplayFast.packedGroup 6 0x265673480e51a69263e0ee81ed1a5925ee39a8737283a1aec49a41ab835618a24a8c6bd126b0f5c3ba49318e721cdc2fb8716925b1744375492780d648d248fc5950e2d247607f81529237003c121823f012a44b2488c00f0772087c14e90d92772053ca358b3b004654bca4d490d86d60d7416848e386620cd4553430781fa0c1a467c05329de1d32466c00f04be043245ec00b23d911be23788bd1ef611b47bc48bd88e211cc83d446fa13a3e1c237908691670dfc9fc48ad8dfa4d023fbc6dd0a8622523ebc3350a7e37043fb85b68e0712e42bf45b786fe16da1f2c3b107c91b6e19c91548be7156474445ad8ab238022d4c4b90b370eb4aad45838766440a281c559123913b67e492e6893f1c7c16d43e5867240021f1c3af1ab50f861eb8218802f406c0f581ef03ba4132007c3e3001e0f9424f8571002e05d2197c02d1c21064e3c48742830b00b4118800280430dcc6bf401d884e10cc7904017915a003e0c28021001e15340c988b30cca0f841f293e90911003e281800f0e0626d2007c503030a008427685a90b36003c1f0801d0b12160c05a80170cee4f1487180a907c20cbc6c2846d1ae1005e00b810d21c60d841b985a3805a08f2281c18500421dac0c944ab87460cd497c432f89da35dc6bc85890b06438a0c2c185065e12ac29d85ad12f512ae28181858956061419781932a5a19ec35c876d11c63a841d689e9001e007405a91110e06168a281c4ab030a1564281857c8b5b12ac0c2832f0cf624b4a1744ab8cf60614258832f03261a4448f83ad125a3e720c2c1932a5a0cbc4db853b07c60f8436d898f030a1db435d86b913f6114c2588691126a09d448884ab124e2542255c017001e021c2cd85ad0be506160c9952d13420cbc4db84ab030a064c35d89de8db7064c34881932a5a09f449a4503832619ec42190bf0a051a363d193aa8b47238c4da89fb121a15646b645378b7200e40f790b4865f064c1f283e10db60cbc29b84868adf02fc7a54537832654b446785370e06064c33d869112da24c2281c75707460eb4348891a865f064c33286db0e06064ca9689fb121a098e2ac93928327064c2d182630aa20cbc2b7426384c6008446685028b47098c0108ccb0a07140c2c6817d03261a7c38185a30ec624c22d1c27f0b4517ce19f81990dd6349a2d1c1930e0627bc007801d0ade0cbc2a880b5136202a44e493bb01fe3d4a131c1930a0615bc2c4832e832719ec2d485a307c60f9435082491abe26542f982630d1a08ac3eb80210aca153445984a10c7e09840c9802721c51f5e45e89f5075e14fc750426384c61a366a3899484c7168c2d486a11abe17cc45e89f5132a1a34131826121811a361f183e507c2400c25084870aca19b4010868d13dd17ce4ca85a30b521a846af859b07c60f946ab85650a9a22cc250863f04c6098401390e30e6a19c43eb90c1119d064e01683e307c238c4ab48e691d02000c2f981dd0072171c0c94d57932a168c2d486a11abe19ec0108d8b09720f941f08d470afe210c85f935f1aae1f5a6c5c3e507c2351c6ab88ce932b140c2c689949aff00b411f49958ee626542b285690a0a140a6bac0f90142054a4cac5a30b521a8439a899521c6153c6af81749adf03fc9e84d6da71a3812467c70313f52136016837306c208fa281cd6d1abe0f8c46783e1109a1144281484d89da0f8c00b800f07c20224043844f03b608140be8d6d07ca0f8c2b884a102ce168c2d48d5f0d4213b401088cf0eb61d8c42688cd8e062332426d0a3211a414c42690109adb13b40ba4d67869645a26afc3e307ca15c406784a09aaf19b46ea4d478b52166c1f283e127d2122424585510ce1332e25c8cca9a4b04fc7e94d21a4ba43147664ccb896226c24f4c703126115be2b783e3002e0f9400e9193093d279625c952693bf0f8c1f089df20fa108c4f0c42b1e45277e1f183e120ea228484749c3a2d203fc97149ad822e1eca4c1c7f707910cbe0a5832e92c70f14a9549458af2446c8b442cb83de0b2a493c71f0ff5238e29e853b1369236e2bc88c3a2364eaa45bc1192ab91f5e38188c28de71a8425146e5805a4ad2197c73728a50ae62a294e08043008400b800f003a0cbc47186e50eda1d7c4c189e906f652bc3f987a905721f544d642b98dca0ae44c1837f11c60cbc66583e507c23a1405081510ebe1ea44f487f3295d1b6e2a886da8817523499084ce865f278415c829313050ae62d6859b0b4616a420589df0de60c5c19789271a4225141c28ccb116e236c19e896305320ae43eb87db217e223493290ef13d21d8c4f248db8b5a166c2d185a913be09ec46d48b78dc6270a379c6f313ca1db42d6859b0b4616a44ef86f313ca0cbc4938d21128a332c010800f0ec627a4350867d020a0cc47f2440b8de61db44f2432f865e34944f443e78cc63b2a197cd21128a332c2d485a30b36008400785ad07ce236c1eb870313ca0cbc3b689df0c4a18340828fe087cf076c3a78d21128a332c2d183e30042003c2d683e707ae351c16e81c326e622dc9f381050e2e0cc47ed84d50ada04a47ec84f70816107c2854d478e9e251466585a30042003c2d689630e320c6c37f81051fd134963b188e29a430aac3724d1ba1a63b32665c9c302021b924dec38f13792ede37f83250366413a5ccd02303c23c12548cd371ced))) (q (ReplayFast.packedGroup 6 0xb470a837306c21cd439b8d81047a08bc5968b2f0276152c7558df10b1a08245948ec30ab215ec42290c70e4a1ffa07bc7cd005a0234964821081271f34016808d042201a470a8e55055a4a1c6e8408d811e1f32045ca410c92290a031c02d03de078c6ff40318a964be2000c03100021f9c0458000806b07bc0ee8e388057228c453827111490006018803501ee00b4031808d0126000400180e51a51000601687370f9a10340f78b5914fe084c0c2885d10b61efc8c0883f000200ac91d8d38830b07bc0c28e9f1d021abc2f282e0830b07bc35982c905c21bec3908e92812700d439d87350ba619c435c941c811b00b404682c7012608bc24b8d78811b061407281ae80c700c407b8063011a069c0d7c02d1a5208c46a541a781ee00c4031808d01ca06160c28e9e811b101401687cd034e000c69e81ef0056023441f41a78f9a018c01a897b0d6600b4293852d086607dc53f8b5504261afc03b8e130c0e1a4489b81a705f60be427c41ad805a06b44a88e18835b08c41178d84811b1ef4428808d1c62062412585d7035d023602b81be80c700d4016873b0e721cd42e982c70ce219dc35c905504261f340318d3d01be35e2031c37306d2099c04681e300c502360168d2d1bfe39049058d6880c700b4031808d012734a406f8d64811b08bc24b406394fe29ec219824f1a9d00d6016837306c208f41638020806303dc0468035005a1cec39a8031000639a401c85c703de024c75185e10d5606b4031847d0a6e217423487bf0cee06542e8936b1d49018e0dd87390e6a018c4968ea4835b00b400181ef1cd200e41b98361045608f441f87bf10ba11f40dd8431124e34f2049ce69005a000c39d87350e6e1ae40498d3d086206f41158675220e45e423482491d4a38ec3fe8851092206b20dec4310d7200b400180390e761cd439b8137107e11a43de81d70cde214412485d1092206be75281ad8e460b32049c091005a0dcc29883610a3e1cd40d64031806a00b41b9853106c2147c39a85e9012600c435c8091035b12247394091a46a022e03581bc806310b401680311c3a07bc0d6803b0116022472080651d3236ca018c031005a2152018c5e1085a1acc39d873503de00c429b82e108d221743df8da5045619dc2e880912442456a048c5b900721efc0ca911f01221b8c6c641ad805a38740188d888127003c07b80350bd210b4359873b0a621ce42938737012603940d78d4f0d720bcca2b8d5304c206b425041af805a34a40f780390b721cec39a85e108fa14dc42e8469223e1efc0488da5032a08ac33b85d10dc6354a049c02d0426024c0728d2c812710b4359837306d2078c56d86b904ce2a5412780e51a9d00de95586ee806b03dc01683730a620d8428f87350e6e08fc24380371cd2381c7388e750d6605fc2e0823103de024c5ab8b5916a623d453f864508e235c401a82131a6a1c840158e7d107e178c37c8682806b080401a40939ce2069c0304035a3f638a401a8d9e806f147c298848701ee00b419780370bba024c0d7840900063a941a480630375102600781af0d5e00b439d873908da10b465b834913221afc70f85b10bfa1c8c71041af801e00b41b98361047e1cec39c8e151d3608c423686b116a62d8447c84210d7e20342d84093801e147c2988487005a0dcc1b0823f0e761ce42ef85b10126385474d823108da23e2049c1890bc6179c0498e3108da264201bc0f7065e147c2988487005a0dcc1b0823f035e00dc2f185e701260b342368b53046238843908dfe859b3aa43908e30812710b40dd806101263aa20d7c0f7011b069c75540378b7e147c2988487005a0dcc1b0823f0d5e00dc211842d037610c400181851a7a00e40f7883f00d61ef43e0885110ca06bc2398d7923f600ec6d3808d1ca6080471841af830a2a0493d8201035e394c71840378d5e16fc0168349000611b45a98283005a1cd485a8037059a36ea1a4c6af0b7e00e411893c2865f00b439a8e9f1c323ae435980390b8e07bc216832f0692451442e87bf032a0aac33c43498bc6179c1a487211c790cbe0078eb9005a1cec39c85dd1d920cbc2ef85e70b62062471e432f805a38642e38039228a217488f87bf01221b8c0ca40f7801e00b439d83730a621ce41b0851f01ee06242fd82030b6218a40f391f90b9a1aec11f8487065e10242f4877d034e3ab23bec02d0efa21560d38e108efb08c453f8b5303da11b42398d3d23f635e22f4c1a71cd91026037851f0a62121c2f48e691cea26548fd840908e235c22f4c00f0a3e14c424387390e7606242d885b30e42263c74f8ea51d521b0c751802d000605fc1ec862f0bd21df443187bd10aa235c6bc81ed23f634f24c7c42f131e023c6a5498f80de11b4204897b834e350a204c02d24aa47ec204823112a308cc6b24409805a0dbc1b082d90e6a2d6c5b1919916450cbe07b82030c521aec8ad40f78e760dcc1b4873712f603dc2fc849b0d76099435040f78bf2069c4a881e706e617e40168361047e147c298925f090e0cbc03580f723f63a5c0718d7c865f0dcc1b48267005a0d8411f89951d620cbc74b842f1a850cbe4d8832f0462263c2048e3c936329fc4c7832e92a3069c016837306c20da439a8737041a2544133823f1d6226c40728d42936300b40018e311d3e08c412786a71632239c4d0c61d1b7d) (q (ReplayFast.packedGroup 6 0x3e12483c50456003ca35802107664ee410f838f06da2cec15880eb05aa0b440cc92d704be41cc0bc81871222475410d8d2f28f608ec34f81f715861c0457d423b8a5214bc27a858d101d07de8ea814b03ee1bfc4ff421b9a5e009c6aa8ec11d22397c21585e511161abc42f829483ef19ec294852f043644f408884ff047635ac0fb8ac084772be40fbc6e706d106fe0df8ef7201604fc7e841bf837e3bac09e8fdc837f04ec09c8f16818f09ac1388264801f031c075800f037e08ec9ed41bf8766003c063802121b2435c10f90bd1a6e2f8c022824703ed003e06383b30042435c1c790f9043e06fc85e81a5008a003a0fbd1bf03d70044a4941bf81d6031c11d82d70ba20ecc10f838f23b61baa063c02121b20ecc86b821f071e43a411e81a3037e10340639492837f0e3c10f823d0766008496285d523b643e41b4912900de160a075c21f00420e3c1d980eb058251ac1bb417980e201dc13240eb8766008402193b9020d02ee05d80eb03ea07cc78140eb8176409c0fb8efc817707ac7234021871e0dbc39a8739005a0b4c05d892d004102ee1c7836f005a0b4c39c87350dd61cec1b7838f005a0b4c39a80eb0ee245e42c6817105a203e43698001083e14c4293851f0e6e14b42d985d70cb6115c24388f9010a02ec10881c3017a06b4a4484f912a224c40bc867b10ce25ca0bcc21b276e045c5ba40eb871e0dbc01682d105a61cec1b985310e72147c1d980eb02b202e41358265037e092ca2a40eb8e6a1cdc3b9838f06de00b416880f905a61ce439a80eb007a1bac32d85d102f208644c740eb87660e3c1b7802d05a203e416987390a4e1cd44c880eb02ea1bac0b7865b0ba206b44bd82610d7d25ee108801712f52656135901905c526461c7836f005a041c168498f835a25ee545933f1505219e6be8e6d10ce3ac24a8cb8328be2dba498ca1d267e285a05dc0bb1676518247cc00110fe487422b40118022001c05a48f58ad2103c37748d7a886435244bc54901524be2410c7310a861fa228ac54901fe24741f587ad0f56208441584770a2a1332430c4b50afd216e99584a3022219ec10d48558b961f72425c69f225120fe261812109f11c263878709037920f61d183350f5f4c7c3d785b6901b156c90747898ab214e43c48e368c8b43843228d5a8ffb103c76a47e7866a55723e6c37f13a616da3bec0f92a891bee1d186cd86f6152ca6046aba882058234cc37f066a1a4e9e5916888171514081840a8d07045c6bd464590561eda316c6990d2606f22f4c5f70d9a06f22f1c5230de917860f0883c8bbf18c42ff81bc8bbb14e42bd44978ac2125a2dfc7a7110e16c229bc54b25f214dc02a45b19a3e35cc29bc0a10c7e38fa24bc3af218642fc6c38757017e19ec726449187024bdc86989a68913011c02984030bae1d32007c00f1b5511f6007917e84af003c12b4431801e47d2206c00f2799102600792ae84a7003c1294369801e2a1a0dbc00f036d0d5600794588693003c4d7432f801e3d7217dc00f286d033600780cc85e7003c1aa42e3801e4b82170c00f25510b7e00792fc859b003c89c42b1801e34aa14fc00f1b39097e007825e84e3003c6b0424b801e0bca118c00f268508be0078eb68413003c9d341ff801e4ec20f8c00f273d075e00791ba837f003c8d541bd801e16c2011c00f004506be4948293122d06ae29e85591e0e15ec1a5829e832714f42ac819282b3010c8f1408d82ce5092000d22d000101862a1936280bf01041fe4059a4de0c3c0e84001835602340008059011a000403081ab0312092c2eb805e80c301840d58189011a00040168e111ca239b40f880590496056442e847d1d62126c74b80dd1b5105660168e11007239440f885bb0f7e36940ca81590ba208c475640598e72149c39b852d112e0162030c001011a06ac4308eb300c2003c0c4873b0e72175c2d8860500b106ae0d581ae80bf017c72841af9a86039474b41ab800200b4046860923fd056672882af1d65024604881591646191c59541598c9a192460c409198362cb43258c36811b023404887350e7200040d7924d005a0dcc29883610a3e06ac2e685c9047e121c08480b902b206b40ddcb2d28be2c920d5c00f005a1cec39c81aa835f003c016873b0e720d841b7865b035706bc6df85b10bf606ac10786288357185c0d541af8b4a47120d3c5c90cdd061618f927682b300b40ac8e031c3e0ac46dd4159a3360abc1598dc2812717240494091811a486404840f799aa304ca618cc281230004048922d06c20da439a873706de03dc18686f70c5a24c40948159234a043c2e6865b017e07fc0c28e5903433354a2f8cc2830b295c51594c314a105660488001245a03dc1b78369061a18b4a0e40f786e614c429383690e6a1cdc07b87730d76099c3e284a481ef068403385270e6a1cdc296917b001600348f7813302e213d404789a10ee90246916800106d20dbc04881a124320c2a048c00106d20dbc18780910bf60814a0940918a5a149c27c916d06e60d840168001012208f407b8065011e02240ed803d0082147c298802d06de0d841688369061e1cd424481ff02b2212c6f682df05c639120accbed1666312c626815918a903de293852d09f245b408740938d7a19c2046c001005a0d841b78e550f9a02341088069012603dc16892351ba2) (ReplayFast.packedGroup 6 0x2b6195853f06fe272c87782e5056e224445783a3073a208c4e789592a6e07e44dc4063a8a2453200fd4c3137d005600a801f015a018c0688189031a061c19a824506ae06b41ac830d0e2605920d6c187048a06b4477896f05121d944b241ad86fe0e74a3e836f056d041e1dd91a281a3092c0564063815a092c056801f00c502b619a81ac803f08ec125823b01a20e8c2ce800d003e16bc0c68187020e1bac1e682d9015a1d94143895081a30c5c1bf83c9056e1fcc36987a921aa03e412583cd1bca14dc068423b862e06b600a81ad07420e8c1ce88bf13ee07e44b441ad8562272a068c9a3248623f2056c395015a0a24a2f88fc815b517c4e24063872a0d5a00ac0ad0706005412794950eca018c1ca8293128d018e05687650a3d00563b2801f002a04bc1e280d1035a0c5c11d8062835b152c1bf828111261d040d683a11a42530449f428186fe1fe43d88ecd21aa03f445440d18316061c0688d1f01420cd4873828081a3007c00a812f078a06243d888931ae6124418b954706ae0e5406844918f62224c6b9863f0316061c85e828185020e84248428186fe0f243f990c705023484248c8b905122292125c85f04964eda1e6c18d030e4a121c1c38313b2252443389cb097a102a1c1c3c5015a0e0c1ca824f02e50e0e0568383121503ae19d80ea87070a243b289ea86df1b4c3f9877d05ad0d5e0c6818706670b4c2c782d08503240441289d4848b0e8c1bf854b056e4c343e64165921e0a040ee88e4815b02b42d785a50e2e06240b283170a4e0c420b2c165074609143d789d8848b05941d1837f031a061c2a58245056e1f3436986df01f224fc16c8395050e2402122c3a30f5d05962d785a50e2e27dc19a854b0316061c143890f02ca1ea48638d1f1ae61fec050863f048a25320b2c37f031206343cf87f307920e6c1868315022252540a3894d00fa0cec47240ad86fe06340c380ad13ee25bc1ab839d11660adc3f986d30dbe1ea44a690d501f20b641ca902f121d02b61bf818d030e0e8c0b285b70fe21fcc85f87a9218e4c7c4ec8055056e435468f90ef0c7e1b4c07c80a1127e0b6471f8395135202b44804165862e061c190833312d2257446486fd06de05921abc32112dd0c963f890c3217e08b2122c39504890b9e1c091270e810b9629e83810656346c3fd40d181a20c7c47c42b7a8ba0f22127c14b049d0ac61bf8692845b361c981935e83f30eec0c4818d025207e210dc0a702a1077635781dd0e6a086c1cb90f9045a00ac0b983bf2a91077611681dd050e23bc485849111f9093e39b83c321f108b60b281dd001a007c083802b12a623c418b8189001a061c00d897d01660e2405380ff2aba37647a68f4f1aba0b9c172878f06ad086e0ee816500560d0a0eec22d005623c40ee83b9049d077601588f103ba086c127c275122d092e07f82b0845b00acaa4810b0772086a10ec3c1043706240c5928083bb00ac0854165aa7e52fc015800d002a0224310810b8a3e261414588f080c7092c03140d191e20c7c4774063926e0ca44a9402b80c60ecc1db821b0b5e018c1db83b10b4a1c6410e810b07660ed41cd8189002a007c068833f025a00ac2b081dd118e1bfc08a9009049a093c0b241dd8312061c37f8115200a077480440d180c616bc1db83b10b4a1c6410e83b3031203441168275176e2312116c189030e231c37f8325209e077481440d1aa7e042c4888063076e16941d983b50b56003400a801b01a2022431084450de5087603183b3076223bc13a89148217018c1da810b0766229c13a88a48217042c03183b70766086e48782751265042e08580630766086c03183b10736087413a88ee843b09d4a7b88ea8437239c1d883b3122a244c399811504361ed4a18421b87620ecc48a831905320e0c1cd87d9056e1e0a085c06307620edc1da839b10ce1dbc085890f11d6229447789030dfe4b9ca01889a8217219c2d78063076e0ec42d28719076a0edc1d883b30ede042c3b683cd043627c413b89328437086c4b282771229086e2ac81870436244c13b894684371bfc1c1831b0fda08b4814410b93ce22d44b08925021625020d6c6df1151042e1c18561043a1fb2031c0631116086c006801b016606b431f88e880c7222c031859d0b5e1cd4376800d003e252443389cb021613a210dc0630b3a16bc44587350dda16ac10d892d0ee219c44848ec90d623a92496c18700c616742d7888b0e6a1bb410d8e1f0312390c0ee88c512161cdc487800111d6240c3b9853d0ab218843fd94bf110e0cf485f92eb11dd018e031888a92230cfca5f406386c21cd41eb9386806b06240c38063006a3852445c3d5111523e64b4864912c9222e0c5818d0d5e0dda433c85f12921b8c4e5485f8dbe1b7449d41ed83da2e623bbc54b226235ca357c00d002a006c059810c8cb7062c0c683911e1e51d41bb45b18cda0e647874529876a0e4c87c41ed83da07747884029872200340c58187003600a478745278312005400f818d025e51dc099451f850e0a4c48444878fe610ae3d490c70b6110360ad817286df15749a082ed11310b0614c9104856303f449d4261873208f212fc3852981092e18c831f127108ee2d281890b5e06341858311077a1c5a10dc8eb0dbe242a0fbc7130f3505e60cd820e81d7070c8aa40219db21ddc77280df1e8d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d048b886d31062219c09d8ecd12fd219ea18816107422632418c0f9106250c44a789bd12e120c609c813b07ae0f641ed905d20b610fc78c4821a8be25fa0fbc3df07ba157c3f4883109b5057e413815f0abe07dc1d08765104220ce14989c69043219c42d4547866a547a0fbc76907b20f6c4c0840f12fe1b7483b90970bae1f7437586c70de9057e3b4888b0a8e2084907815f22e224644c081f712a920861ef83dd0f6a20844bf45478e620f7c1ed83dd017e030448c879b0d3e1bdc2518e4d081e25e44c085471065222e398882707be0f741c083a104fa224405f83351ac60f243f887eb0a8e222a448c3a10702058c861833522c5222e445875b0d3e07e4491488b8946393420789aa90cf0a4c13e892b2a3e07dc190896690b70a4c4eb47bba8761d6c37a436989820da228bc3df07ba145c3dd87b102c6035c0ab4853890e2692427c6471ae511d63238474906f0f641ef86dd0a86465469146f3881e216a1f1c3e30de5209e1ec83df104e20a44298545109d0f8e41b87bb07c5214e28088271052214c2af84db106e1eec92e811712fe1da4a1889d090bf15142a589cc90a726ec416c54510a5209e2808831104e143426d85451375209e28088270ac2157c4ee882d1375132e36e84cb1056223497a482d90a61da441689810f6246d2413c83107be0f7426d89bb10a6209c41687eb0f621ccc4ee8769236a2602429c3d907be213e07f84cc89b70f7c1ed811709b520fe03e832d0291134e1c791ae89a3134428784d29047067430e8218901308240b747fb8bf2128a3f6c21f06b60a8c11f90f7008a008a192c3b90386099c192836b062e4f4a3d7d52919d51e3e19b88e28f0709b4679477d8d62446c13047778332507a281c5470a051c1673f92230e091c261ee83df0fd11bce287850d09b31bf426c437b86f603f49e5815080c338dc03088910a22208c2ee46ed80e24072372c54f0e99112e020844b207d0dd602183748db70ee419e93748da30ec46ef937703860dac37b94cb04cd1ac629d85028d5f16748fe462d823e30322efc5652525116e25c938e886303f407f8c0a82d718c40b541b9849a016c0dc41ef83de0652006c00d0bbd0da6006862c86ab00343844349801a246a197c00d1b7d095e00682568657003421842fb801a555a179c00d22cd0b8e0068db684a7003412942cd801a0da20dbc00d036d0a7e0068354849700341a44231801a0cba117c00d05f5033600680cc843b00341794209801a0b8a0ffc00d059907c6006829e83bb003411841bd801a08ba0d6c00d0411062e00681fe830f00340f84165801a06f2011c00d004500ae31f93be801b00ac141800c805700ac36881dc805700ac368824a8057061c0158391031608fc31f81ad02ca238422d86b0835b06b447088a30db6232c1c086d1118a0a2446e8273118e0874472832b030a1aba36dc02b0da308ac00646b18316061c941802a8d5f0ee44644693872a4102338c11128f1196e1df823a8bd3067476545e38faa4e545b145e18faa33ca2e3c5510e9916c637e92f1263d16be034803f0bb21b92182c30505fe0dda2d5c2a326cd16962a28103099d16760058007026515be55b8b0115f614deaa893aa8a530904959848a85970b2c00145279fbe04e478c452587720dac15280c686af14941ab451f8a8a2472274c55911590ae608182b88923052ca0243e7885a22821e6c36329310e0e18c93f280af015c2f0418d831a17a21b7c03d20610db62b6883e836b0ec436d41978b8e065a014c365005106060c081b4853f3bcc14f43498ad20d2212bc32f04ad0b7e1b68852849f1724a3641af864e4bb20c4c327261503462e4929e80530dcc16f401f854a1b4200dc4b509722b6a00ac9830af50036127800d002a06b400d892f005209fc4f5401b8316061c1c8823d0142511c7874015849e062c0c380151e1e42f41cc80d1003e06244c44015801a093c00d801504fa06ba11dc73529e100563318014806b02a4607401b8c7e006c05081ad181e262200dc63f049e062c0c3823d07320e544c48777127100361b7824f0316061c00d800d131200d43d888931ae618fc85e89390313530c4be40358a96062c0c38d1f1cfe02848738938801b09240c4800d0316061c2c1823b0722255c4268001047a46fc20f84690906126c01a8189030e0e0c4048dff026e38a21c1ce0b026e399200dc7350476006a1b7c36f049d006e0c3801a86df0f140c3836f00370e641f3801a86df0f1400ac01502f90c961928ecc865706240c5826704ca19ec2b742818a924be211dc3b30cb506b611d8735049e0e640d690f90cb63aba0d6c3cf05020efc1b7832b035a26121b7c24f0732198c78743578a56124c27a432b852609fc48b42e5813a047a140c23b02f509861c287d4849f0774015824ba5620a3414188f0848b140476241f9881e178a0d6c27d1251042e1cb86528037003400d81ad03f2042a11dc76b035a003400d80b303f316c405a41ad8316061c0d68261021506b60c58187072608f4015416582961cd429440d1803e24e201ac39103b606242c183b31e1e196c9188034815b21146cb401f802a0dfc433801f1282252449d853f2a4a2244449884f10461fe44a695370bba4fe449f855b126e07e4454401f802a02b400f89e2815b219c1bf853f065602b48a583512981) (ReplayFast.packedGroup 6 0x211486387a9108642fc3518731075a3a843aa867f262a347c6f290d50ffe35cc05180fb0b7a1b0c327886308ba12fc3f548c78a7a15642be88450f524e3c6f28b66918b12e42588ce2917722ec460c68d185d22ee2ac857d108a1ea445f859b117522fe9d58c2a91774eac5c648b99bca4eac60f445b88b612e45b947b58f52431c3a28d1f25fe35ca384c5591a19116e5bb8b150b362dca128c2510ece342c25c845b0e121a346164709897215fc42287a90f6a4e545ba445b84a21d9c38442519a1e094468588b117b6342c25c8d0f0ab2116c29f857d108a1ea49d58c2d0f6b003c19f87b4916312e41d6853f2ab509460ba82511172343c2ac853f1162236c61648b989624f3c67248b18a7e15649ce939318da22ac5ba42519a1e05d42ac82511c0230b2128cbdb0a7e15c41d68559273a520c7ce857b18da1bdc33d884907ca1e5c0b3927d013a339403c80a90962039e12880e6915f061463694d7051a2be222dcd0b08b62dd2454d0fd108920ce14e874487b70ce41ed483185222bd2410c28b16e11ed61488af88f672f641488a9a8e5709e457b470997b609fc68546f394de2f6ca108d0a8baf21a463645418dfe28fa28bc1dd0fd90cce1ca8199053a0cca1efc67b225503c607883de805714f40c9802b1f39136e97b91190bb910460788957079a0f7e039813287bb198c2b8814b048e1544a52845f1baa45d42eb80b10462095c2008411252d0f6e1c7829d0e8a06ca1ecc29d06764f4a1b4c41d0026131a1a9c15b02e906ce3da88991bd650c437b811107c905de19a801482bf145c1a9817702be136c0d9415f86a605dc0af8820836715041a981770ece22a429f83df07ba1cc49458557071a0f641ed8369137626944e393a309723eac490868d0afe23fc49e884510921ea486388171a3e43543ff87432a16028407c86d30c7e264c7c889bd11ea103c46a936512b606cc828454186a605dc458883089b722a429f84b10a810d4e3b188b11152274407f8833105221142bf84b909b505de45889f911521d9c4f684b90afe211441488af1399057e454853f0ab6057c0bb86f30af61cc41a98843108a1ecc86187a902221cac4c581171cfe45c44ed894b12d61c4c1f2417782be22a42ad88b10a7e27e43988709108a3e920afc8a90a7e057c1a786f282bf22a429f855b0af621143d4815b1162057c0bb876322d22742395c15b0e5522d62eb83fa916322a42ac853f07be0f74399928a915f03fc41948ad844a094a455c339001d22a60af89c102be0f641ef854501fe047c4a186ad2919229e5be82529147130496d489185320c6c8a5488b881e117ca1c485f89860872429c56d035a05ba031c0630d5120de20d8ed490670f641ef85390999207e38986e1092613fa40ac0bf11e91cae1e2815f02f51bce1ef83dd0ab64a2a28bc15f02f91346369824688ef1bf423b44cb8202134223bc3310e55057e2c6815e88eb199471f4435883602220afc4350996057c4c3876b0de5057e265815f086a25d425b84cb02be25d403f888a886b145c41b883302be11d421a876f133510d62a483d907ba02a423b881f102a10d241bc83302be12cc2568771132d15061ec83dd0a8120ce41b851790661ccc3b8876f13da057c4cb8171117615841d7807f0a960e3428b888a906f1da40af88371146267a41bc8370ede05c4429873302be0f7c1ee88ab1122266a429c15f114520de3b789b306d22692419c7710ed227ca268c6e309a120b6a00862289970a4c0af882d0996265a416c58d1066132e3b2876b099620dc4e8885f105920ce1ec83db10a6182c25b883289971dac26548a5892e16fa451c07f096e222e1ec83db111501d622f854d029615942e280cf1c9a1bbc34e807509e2228600085349123152c2b087eb0b7d222e798908d23be41ea21ac3d907b601fc21a488787fa0fec003903a90a7221c4e3447587b20f7423a4833a136423481b907a8997221c4e6415f911620cc265888702be0f641ed89cd11621cd42a787610296159c4e883a310a60cd44dd8897134a117c20788f50a6a41dc0b3816d09860fd4117488b9066132c280888b0746214c44389ba88171b8c205488b8996221c4e6876113a1221e1ec83df0a8a03fc35691b490a70f7c1ed855d0dfa521c98f48338996214c41b89d10eca20ca42dc40f1daa4f9499584c109861aeca84823107ee08723f4c7e92955214e265854b28be20b625583e30152214a413d1b50f62224c69147bba64245a2265c15f09961eec41381711181209e0b8815f104322c41b4c54b06d11eee26586f39042262a265c76f09961eac415882d12fd132e4bf84cb1ade25e2265c54f1bb223cc28f81f78cda41220afc15f03ee132c3b0876f1319136e3b689f28997057c3b081f702be1dac14989f287c70cd42db41f78e66057c413876f0ed60f8c0fb885b13010da61ec83df0995057e0af836913f21ccc26d81f713b5136e0af836913f2209c1f1c561075e058e37980bf02c639643dc86f7113a491c207925b28750da60af882707b20f6c3b48765131627b41f189db081e423483b84b31366117c2ef83f306d21eea1f1c55f24ba1edc88a84da82bf057c1f185611063517c4e843e382be20c20fbc3db07c607da433c3811d9920c6398882707be0f742a5838d0fd61fa43d387f1110e1ed486a91691cfe)) (q (ReplayFast.packedGroup 6 0xb149f342e9838212e41318d0c858b059c37b94cb04d108de29f8237270207043d384b9217e34349738c6a846f2ce49ce8b76838314fc076c7a3270103a625f83d70382003c10f83cf07b21db43b1876f07261cd40ba880f06ee08dc68280ed11ba03a441840ed98520cc407e871b18d212a47f482c501da091c0828ce1008602a47bb4237843e1cd41bb823711ba03a4a6c845d0afe21143d4868d117e0a4455740e981d249fca6a4237846e4b1c123423788ba23042bf88430e5642fc9738c58838312fc1eb83cf07b21db43b1876f072605d440781c1046e1c2417488b88e13091c33685510e1223120e0c4bf07b21dbc3b68763038222bc45ccd0504fe2f5a457c45d05d314fc45d41c1897e0f643b7876d0382203c1eb83cf07261cd414e84d30442550c47041c1897e0f643b1876d07ae0e4c3b783cf101e070411b82470cda15440ba82e90e1315c422f922922ea233a174c1c11aa20f6211bc2470cda1cd408f8be306ee354405082370c9e03e429f81530f5221142bf857b09721c220e0c3d9097e1db43b1876f05d2070422e853f11b615fc395c843108a42fc3d48261115e30ba174c3d9097e0ba43b683d707260dd432781990e55193e486931705ad0ba63b687630ede238c17481c198522f5c6848c6919c20e141308299066212a40e087a685d3239422e871b07ae14fc46d82e91eee193c45c877d04fe30aa472d4d308ba14fc05488da91c71db41eb88e191961caa46dcce319ce166c5e148cb833243a4120874725dd2316956845c91730cc45c647b39ef603547e2445d88ba231468246d9a8d248a225fc17d07b21dac25f817286a30d448a544bf897e0efc0a583d90e6a171406787b30db20e6410f83771a7e03c60788264853f117c8ba829e915f4b9c5f848578cd2195c0b2481b84424c420e3c1c71165206665286ff18851fae1dc93548db31fac36c42e985d209fc68686ff18d51ece4728acb0522328231cc63916ed1cae3d9827f0e551cc62de87308a074c5488d85028fd70a1c1458ca08db31fac5a444bf897e1b645d644bf84fa12fa3cad41911351e4e2cc8e0c8e63206493d46f38f2a206a002c0051035193e637831b185d18e637f8b3885d32f7437f82e88a83150453845d78152029c5ae44878ab61e4c406445d89724faa1ecc25107b2121c2eb8d0b0c722f6c3b28d0f08ba328c1438b7506fe4f3c4578a6e8c73175c685827d0ee2328a2ebc29304fe328c5ed817114de1da42eb8d0e890f0f642438ca319ca09441498d0b0eca343c05485490955121e1ec825108bb232c537845d1a1e121c2eb87711a15175e1488af926e6175a243c7710de511763b4825087b3094422e873111b618e424388b9050e0e045bb88e107b2193c3f8448784a218e446d873108ba4e8c1438b77090e0f8a1ecc3a3295a0a1c1468b2714320f64542463988ba236c12887311172238c31c88e707020a4c143828d10ae286454286910649239e1c0828711c32ce40c28a188c7318e447048e3850e2dda31cc0cf05260a1c14688570c722a12470c8b911c60a1c5ae8b39063e225a45cc7651171236e22e873111b60f144708173043e4f3c0678d3f11cb0a4c1468af691c311741e2817311c2094439888db0ace052c2a6845f00ea033c2e286ef28e603cc29a8739059a19ac1f9922891c311741e2817304a21cc447088da91c70e8c1ce8c6e91c3033c72648dd8e72455a46dc45d10ee1cc410f912f0e62117495f80cf077e087c149828d04ca338c6868af7038602a41d18c6b063e0a02398c45d11ba236c22e825111c21cc240cc86510312386332854d255a02843b2827d17ba152c25546d985262f620afc15f0db106060af81808f0b057c3c2481982be206240dc15f1035164e0af8592800b057c00248db84a2117446d873091bb09f41438b1491b71d9446d8bc3073e0cd4a8f8cd691b74f5c3d487f304fa0f8c5ee47318e62117245cc29310ad117622e88b889cb1394097464f9432125c5bb445d84a2193c0b887690b7e236c24b845c91b7517c53148d59c7e4cbc8a0464f84a21dc4327945f19ad193ea1f864e90c738fc4319140919705c41284515815212b428a48c9877e052c3328395043e3bcc96291db109a02c40de93b91329231e1d3811501fe491245cd45f192d218e004932e816f0f4c05b91cf22a5215e1438b728fd70a4c5b94731852609f45ec44bf84fe3282015c1750056328c25f82931a1512fe651828704fa2dd4a038bda84a305f4015c02b1a0e047c61494c319e900ae0ba8251005612fc95f8767076a1a7c067879b2746171413483d704d60f547d4885706d60b543988fab287e2d7225fc773005609440ba853d279e501c25f87a9108a15fc2bd84b10ab2339a25fd02f262a2d72015c251097e00aa398d495185512fe3b3873110da2f3425f87318972193ea2f8cf6897f21b413f8cf6805709440ba877300561176a2f8cf88057156422e84b1096a12fc015853d272222e2015c02b28be2f32015c38d0a7a0eb43278cb3273a520c0158c590dee185431083e526ba06d2327c665075a0e342ac853d0af63e7401588450cf61ea41768d1f03320284245925f252d12fe2ac939328be2d9a22ec5590a7a15f442287a9117214f42ac857d108a431c3d488c708ba43543ff939d01f21b4c4de8b9e88bb08ac29e85590afa) (q (ReplayFast.packedGroup 6 0x1dcc2a8866d297a1c220e9c17503a6142c477447d8aa605e4a9583cf2aa60e442ba880f08fa208c310894b07c2085c01685fb060a072c11188dd06ee077415183488bf754ac2a9847d0c420f844419553042e05e44a593fc88fb15d42a981792a56554c2fd817504e3203c094856d079e103c0658271045e130c2d58ed509fe042443f870d0d82034423e4271825215b41e783910016066c1f0820f0c32187c111834911ba215c13886e10ee517ee2ba81752a56554c2a9817903a71f142b68961079e103c11780cb0986074c27f8199033a201490a8109042e4d9c85b818c8aa700040bc95532a5615d4407850b0bf625940ba882307220c14475876d0aa523ae0cd83e112d6185c475430580da059c8b99325060a1af410b4965aa5617ec3b685750a16203c0008179079e554c1c887c512ca20dc2a9c5530e1124860cc890d21d120de411950d05ca20dc49086cf0c2e252c8b948378ad213e441b9505289117ee2ba850b02f2554ca9589e511de250c2fd8175237e018c3b988cb021216ac10e45fb83360f8410785fb0c460344495c109037d23be49587c509f6201410b85f711dd25ce6798261187525ae2b48ed509f21064386825692cb001c0cd83e124c6083a4b0c0070336074a111c36b04460c3c49bc70d02c9007e260801e83a70f841078619226d05e62ba81d3126e05e249ec1990c9d24ae1f6892a926f23d4285481b8f52347a0bcc5752a5605e449e44e7a73a520c5cd44e192ca337a0bcc1d30aea142c0bc86212a5613ac4b5896103a615d4285952b02f21884275881b12d505e62ba894503a615d40bc9209127105e649b81d30aea142c27589610aea54acaa981d3101e24dc0ba84eb09c2139c43f850b072205e43b188ec92d755541f048ed92de128c24489250bea114a0bcc77311da21d40bc481f8ad225bc25184a10a4613fc40f8715124924e62b484a30a46485427f493783a615d4285952b0042206e042881b126d074ea95857503a625ac33294bd12721994120848b11ea42624b5c575128a25aca9581d30eda1d9caa98973007625e49a3808900d64caa4bcc9730076019c044862103f2103ca0f89759106113a4b9c9730c4242e44b44973aa3607cc3e84971854a095a4b5c02112d602140e9857511d205d24b7c40f200525ae2ba89452a56074c3b6951b0ece07cc3d9496988a21154023861f0805257609185aa92130674484493b8336251c86d82409257287c47741d3aa56554c2ba856908ca103c20d896924fa24ec4a2923507da074c12791a5125511962b484a30942496c232895c803f1c3400f4969883625a491a89e50f65074e0e9824092d3554c4b481f9268e4f8c8e58883041d23be10b88ef041d25a64f287d092cf075c1a4495b9ade307247cc8f912b609fc5ea4965983a018467949618ad223d42508467297525762fe91b892b347bc008895892b723e413f8bc10efa2e2a476c553016a46f477f41f3896212d4331939d1895078688888ed047d077e0f081f303bd2566a66812c92ab10642fa943892a753fca0b48598ada033c2e2893709d621624a7c5091dbd24a613f8928929b24a413f8932929701bc0328216929315b40b781270112214c04c8020928f066c1084137800604dc7f5493395de21b458143f7808e0fdc49949459b2a05d2297c52f0d9d250e0b3817488bb023ca95857502ea24f4093812108ba02c412e494195aa2b7c2818adc927f0dac1109542927b05d41e79464927700840588939815e24de0ba83cf10a524ce78482408c6718cc7a0493183324bbc874492f87da473427d492d802248d2495c21103a7066c04441d187da4d9499381d103a64e0a494ca99154238dc547424d84ba4a34494807f1dce3c34792824d15320fac54b492995522b7c56e878915ad077e0ef8f0a82d71754121816b0cdd249631b86a092474e5c3a88a0d090e2a8a2eac2430baa08f2367c52d0d9e0dda298c5312876000221ac7fd086a3b52490c4c10d9e4f1c0b2491d897212c45e3491b897212c457349198c3a53b248bc29901fa53d248ac53f1289244e0b49346900320042ee4911889e010422a490f8ad2095c485c23108324a4a484c22302c9180e30185f708a9240e20793e492030a4c13e828d153d23fe28885dc91fb0fa424548f998c64b9c68048f381fe337a478c55106551c4e61d948d1a05018e389806291df173c311465b843e196a476c045237d23ae26082568a5302c4a5e852891d3103c2b4885b035a031442c48e78082419a472c21d08b9238e0a6948488bb1174057802291c3115422885cd0805078678b81e12095207e2b5881e91830cd446048db8256048c01148cf833242f2462cf67115d2306193833117d522fe8f38c050dba2ffa45dc327157122e6476814490bf217c27f48af853a0c5232cc66b0cb2059222ec45d004511f614e871508f920c636e84ce9043105430c844e9013075c11d47a3a0fa0f9c4f090748e570e8c1d68b96813f049c0d681d7013d1c2610e84c321163b52331c4b5096232ea254c3bf10110186080806088bb075c7af445b84fe2a4a174c66321ed0b160eb8376858308f412085c91de908de18c82c081d312fc1ec876f0eda08dc68280e9104108de25f83d90ec61db407482370ede14fc1748b7316ee116c25c857f0ab2210c85f8291150a070c1eb81750da2) (ReplayFast.packedGroup 6 0xe443b1875b09fe2214818836f02d600fc486894c818b54ac1e783d70036103c031857503a203140e982a70eda0b940ef84b103da1aec30d861504ae222ca1d85330a5614c420785692a560bec27f951b09c21bdc38684e685f7059c1aa41ed87ae114c95980ba83bf103c0ef81ed1ece222a153c1d3018a0744a9583d70036103c03185750ee60fdc0f6822f84f224720f6c1df11f6114c44182ca83a703140e8952b079e0f5c00d840f0ad2018c2ba87670ec60b3c22e81df1dbe500422386250b92172c2e781ed03a6222c914875b1286146c27f41d3896212e467786dd19b503160e8952b0036103c2b480630aea074c062876d05ca08bc25882a70cca222c42686850d761a2422982fb25661304120880f24d908be2ba82e50eda0f5c1178167125503160e981d12a560f3c1eb801b00c615d43b983f7123603121fbc7350ad2117c6a885510162238c10e8174818b54ac39a9033081e15a41c8814b019603140b383f7037e04240688625231617dc204d29b28750fde22981bf0212012c1fb840883a754ac03187670ec6074c25c8b0328be2bba0e9c57503a605d223ec4c108fd1176207856908aa4f8ca00927887ef220c24741d3aa561d8c3b381d1079e0f5c00d840f0ad2018c1c8816712660fdc0e9888b07ea1d6c42f43f788a65004312857f01a207d642290c71251074e44183f72042470a0e8d52b07ae006c207856900c60e442ba88f512de128c291802103a6074435d918b246217d496b81f501a2173c3a6875b09fe4d740ef81ed097212c467786df1831074e00d840f0ad21284233952b004223d41e78063072215d40e981f50eda0b948898453008e214c117836d89620a9e5748aeb15561e2457041f5881e148c92088f50ad223b43b941d38036103c25185690942119ca95802111ea0f3c1eb80630ece1d8c48d857f2066211442990c71266011c229918b01a224a20bcc745160d006ea9581d30eda006c4f2866d1aa2091c2a892290162433200dc06303ea05e4a9581d30eda006c1eb808f0ad211740ef82a686ab00241c887c5282a01b4269932523a24c720bcd52b03a6006c03181f5011e1db42ba83d702ce05e4153c5750afe210c85f82a700fe142c79842a795b62a542f98ade83a70d542ba806303ea023c00d8773206615d4172816708fa1994294821d0212142c0e985ab26ce0a9c315836c88fb12d425886630b5a30221aac5752a56018c0fa808f00361dcc172856907ae0d5411781df08bb14247b3806f23c905e60ef850928564e9200dd52b00c6023c3b1806303ea0b3ca9587670c5205e400d83d71dbd05e603181f5059e54ac3b383d706aa077c0bc42cf9ece1d720bcc62928e205e42bf807f10863ccc86182cf0c16203454f435587ae059c2ba850b29010c16581931515cd09362cc862a83eb018c04781f4845f4e5ca38857d108a431c11793691542121c505422f951e121c4fe41f58aea0c14172952b0eda1d9c0318021014207d425884b5045e074435d91130bf2525c9e085090c4e1ebc60485cb0dbe07b20e8c3d71dbe25140e8422fa7522a5456e8adf27820eb440d85590cf649aa0fac3052a560f5c0318231049a077c0fa8509222608ba126c575060a0b94a95876d0ece018c1aa86bb22264f0428485750a1609321aac57502ea0084a9583050eda1d9c1e7856900c63e841aa89410fa213ac25087a3008e2522182c0630c5254ac1eb8569060a15d428587d086ab018c2ba850b08b90c164f2801b129e1bba118c2311f75093e1938331154908c606c8f16845f3ccc06c8fc682f32a542438a0282a7066c78f40638aea05d42ba817900c654ac1e7955302ce093c1188305010a54ac3b687670ada0e44207822f10b6130c15185ab089213fc18580f9021214fc37b870d0e2a07f473b825703ba1b4c8e194b3091619ec05081530ab24e6c3a841538a7e0d54288857b108a1ea40a9435582a64edc3d593491a050c160328089033600ec120865f060908c6a95824f0eda1d9c0bc81670aea018c03283cf2aa60d5431080850ada103c11784c309fe14fc37b941b0eee24640848591121e08c435f863f08fa1564783948306960ea45ce84db174511f63c184b10afe21143d490c71ae61c4a1aac089033600ec12086bd128e507c2a9424f82f2059ca958575101e018c03283cf2aa60e44127835501120d542b6840f045e130c15185ab086a13fc9da93c7061621fc180877328ae042494b893f11950d560cd803b047a09041b593b506161dcc0e586690445093e03185752a56554c0bc856d02ce093c04283cf081e08bc261843509fe113437b9215252e507c85b853f033206741aa847d0bf712e42588c5d273a33c223ec53f0afe210c42290bf0f5223e423e8d671e0d11f6084895b02020cc47ee424f80ca02240cd803b0482093c23e941b0aa70fb49d2447d9276251c20c910127490c16182870d0e2a095a182d3a5061e10644b8406382f254acaa9857508fa0e4440780630cca2134a5e8553060a05d42fd862112961b044b381090b5517ee285839100c61994426880f0aa60c14a5e882303a5154e03185530a1618848168fa3042d154e3e280630cca52f44268823101e0f3c1c881d3106d09c6260871883a7032c47282e5121e0db4084859080c705d4031827103a5018e0e9880f0a1605d4000812900c6)))) (q (q (ReplayFast.packedGroup 6 0x18548f84685a06653fc0554673867a1b42338c559074605da331c68b15d9193e93493bc826f00b409b423794f229ac51b8237148919363268d168c63347c7028b828a73045419386aa815714e4a7380ab002e14e45888631123a03b2318c0ab0a7254ac3188767179518c62ac80ab002e14e430dd393162114e605580170c3609d429c8b5a893f12e424f461b8156005c30d827504fe2d8230dd52b0156186a315ce7f164518962ee911b1bb1186e00b87670c3609d45b2461b84ea156400b8575273a3804a418b3516461bdc1f2812902e917ee09483e4842f0cfc10b4553867e2662281c76d0ece33ca270ce7f171102ae25885530a0617ec30d80ab09c20a2c5f244e18a76138230dc5fb0a06005c2a98b191636191c2bf8845218e1cfc36e8b128bf7154c13a80170bf615fc42287a90c5517ee2bf861b1089140e31280170aa654ac28187670e3e17ea281c553002e18942ac938f0a062c6a315c0a90a3e2db2312d52b0ece154c819857f108a1ea400b862504ea47c2312c57f108a14eca4186f70c4a09d430a462582520f9413a861b0efa2cb230dc7a92629185629d8503273a2cfa2fdcbe926a22c722fbd3ab1721169620785a48bd715fc42285eb0d1a0e3c5ca45eba18e2fa49a89369163a1ed45ca45af8d1a2e4c4278b908aa7154c3b6952a8aa712c42a945a5a17e430c2b49385286237ac29586708aa714ec2a985590afa21143d480170b4a16bc054828b0bd5169600b853b0aa615642be88450f52166c05482750a3e2daa2a9c4b10afe21143d480170aa602a42d585a48bd7147c58945afa7262c622d5c27504fe2e022d2c51f17a9154e3b1952a86f71b8c2d2435786520dea05dc3d701750b3e16783568a67197ca594531870a245a0f7c5bb03dd134e1d884d28a4707f42d742ff85fe540a174c39905d1145e00b80e8887f10fc8ef451380ca494a288c21f1a7d03ae1dc80ea856f0dfc15b4509864e539227fc7d714c108be9ea822f0bfa07e2276c39f07462f2a00ac53f06fe0052273c0fd2489138641d93510c9a144c97244a196a2490c64a448f863e16da243c275168911fe07f80fd17fd111e29f857f1086211485f87a9088e325422ed39d187d111e702930725ce2d4220acb451bb2322a1fbc0a10a3d0dce889891086df1564276436d9702191c5c1435786ae2ec41458b0c86af09fc13a8b4c86ab32441458b4485f73b745da42e5850e2cba167c29304fa0a1c58c42cb8ad24c02162c2112576085a09bc21f026d013e013804f28d508ee1f6823b1da90aa62fc84f4854f372485442718082100a127d505058908ee1f6954a82a7054c044422f881e4904207856927aa25bc291892483eb09c427d41ed98ba078629f939c83bf15a450d850924e1074e31885f50d6e1a820e6c3b111b904de0e68137119a0dda0e8c21f072207820b5c0270ce6013e31f8fce802f54ac00b821f072215d40ba89530b8a013c093812129b6239209bc2a5039e145a04fc1cd12ad013e00b952b07ae003c2ba880f013e0ecc10f8391280e254c06794ff0b8a44ac3b981210cf608ec36482a90b3205ac29f86870bf60424207841f03b615a41c8822b12de12843a6845908ce18fc429819b010a013c1f080a10c1214fc084857f108a212440e878d08f21ad466d80ff026d05ae00b85c5024253fca9583d7001e0ecc10f8575101e027ca03877304760aa42cc8569019e0e4439a94df0d9e255c895895313ca46940b588590336054c1f0416b8e6a15a41ab85350e963b2c0fe87d0818b1b8c534409f802e087c0e29032810f14fc35240699f4204844298467013d018e20a85f709f5016622a8451003717348c540178036018ca9583910aea0314043805900ca494c94a801706e608f202cd52b00b21db43b38087018a0f3c1eb801b081e15a403188f50946148c889867b0d7207447d084ff2a361bdc03484b102d62f2c2f58a6082d73e74a4183af144101a6165929500d20cdc83181e32095016604380c52a56006c031857502d6074c3b98735002f01941e783d70722203c92981f5252a0bec226823d002e0dac02c416b8aea54ac031801b018a021c0b588f5045d05ae1eb816b03a61dcc39a806507ae4a540fa844d0595074e167873700ca0f5c94a81f5089a005a0b5c40f2482119422682cb252a019c40f8938810f0314a9583d700c60e440b5806524d2074c3b3876d24a64a54120823d0cca24341b6952b018a018c0b5806524d20f3c1eb839124a6021c94a8009047a059c1b5890d03bd074e031801b2a56074c25c891b153e222c33d8aef0a7e517c581876312da2c120e9c1d303d907d603283cf081e203c17d9253252a240c27d8dcf048107b6062816b00c615d43b9873500ca49a4a9583cf07ae0e4440782fb24a64a5411e864f06d6077e02c830b060e093c7ee41d3818a05aca9583d700c61d8c03292692a560e449299295047a243449981f50afd05ae062952b079e006c207856900c623d425185230cf605ac3b3876d0d7251c40e88fa109fe4e5c37b857b108642fc491875109622baa0e8c885257240c20b5c01b081e148c251924112de23d406280792a560f5c2b48063072215d448d857f108e1e840b589250ee617f427f811120620dbc0a1803f0c9e0c1a0b5c063003623d448d840f0afe211486380c50a46128ca9583d70ad2) (q (ReplayFast.packedGroup 6 0x54dc42190bf1bba211486387a90bc6317c62e8d1f104a35cc2f980a1166a18fc8888b9a8bc7021c0aa80ab04b20f64a9b88450f52210c85f85e319de39fc0f485f3183622ac5e445e3876a021ca9b8845218e210c85f85e30be60b6ca9b88450f9654dc42287a9108642fc2ac862b1c021ad45c445e38f5219c473f83910e4e306222ec3a329fa1a9c7ce4259aa360554043845d0c4a54dc52e8a5f1086211485f87a9218e37742f98631104a28ec5108a151156096222ec559010e02ac22e8ce48baf377408c86c08b0309f41438b1082ab14fc055808702aa175ca9b88450f5216043eb88f28baf1f5c673445d9002335a0aac53f02a90ba636887a6842f029c59a41e9a7022d8a0aac0872066175c17481550e6a54dc42190bf0eda325422e916f053a2ea4248836e82ab0ba4a9b8843108a42fc3d490c702aa3254649916f1a3e35cc5d480a10c7e4b148178b4482ab54dc423878b0f42211486387a910861f7c85f815519e643543ff80f90da626f463081190e020c9c0a382f10e5a01e40d881e90c12085c7804155a18e1ea46ee931f22de0d2c0aa815701f202843708c5f179222ac2f146e183261ffc31f86d3137a2e6c962902f16690ba638f9537108a1ea43709537108642fc98f834b22de21143d485571cfe055c9c98b8901420ba4591471faa6e210c42290bf0f52431c73f8c1d183645bc1c68bfd1cfe055c60d8b89014235cc31f9111205e18aa2ebc0870156339c05580870ab215ec42287a919ae145c2eb851e8e2703f419894428dc339fc60e46d1905e437a367c0fd288516be08c870721bd15e607f81888a770ceca2744b186764cca257c399095d07fe1e1814b07320a749e381ff153112be14e93c703fd0d3e1ca8652810f54ac0438763095e1aac2ab853b096215e442285af10521ea44219315069e2db22d7c4b1271d12bea9580870ec6021c81992bf010e1d9c29d85170962155c2bc8845218e1ea442187df206616bc25787d527a24c541a5834d01f206bc3648ba28b5f021c3b3853b0a2e12c42ab8579108a1ea442187df20661f549e8931506960d3407c85af0d9209fc0d78c768d930e4436445af8a76145c25885570af221143d4931504fe16ba364c1a30d530ce493945f78722068c19c920c8bd701f457245afa75630da0ffc29d077a0cec2d741a5a18e1ea495141a383321cdc1ca865304420ef414e814b278e06940d181ff04a6453446286a88b5f39dc0c3871103964552257c5f7095e16ba1a7c4bd22d2147c07f834e8b470a7419d819905a24c4c73b4577872a087c2d1849086bb0dac1ae82d48adf22b4329446b85162d42043d52b0aee021a0bcc11903e5021e0558179015212c44bb8b770aae021c5b7417988d614ec28b84b10aae15e442387a1108a1ea442187df02f215bc2f586c907221f549e8834b069a03e40d78ac3067e24f2364c07d066e051c08c829118f117ae29d84b10aae15e442287a910861f7c3ea826106960d340d78bf88adf05e4235853b0a2e12c42ab8579108e1e2c3d088450f520e44055856f06720a742f586c9119624fc98c46c9a7a203fc57945eb80fa51bc19b80f9028e26f408886d329f20f922b7c53b0a2e12c42ab8579108a1ea42ba85eb0ade05d4a638261187209fc5ca45eb84c20a4461c446b8eda05e629d85170962155c2bc88450f52210c3ef81790faa4c541a5834d035e31ea0bcc5170a7612c42ab8579108a1ea42358391067222ac14e85eb04f205e40cc82d101f24f42235d31512e50d3e266834f08d5065e6d2883f032d1b06383933a8823033c20885c48aef12c42bb46b5843e4c7c41c834b0cf6064c135863f03a115de2bb86aa8d63090c120836b0442066c129830e8aef156429d8577108a210c85f87a90d4a1f52355c0ab01d11a961a5931e8d1706644988d7505ad1a1e36985088d0b1c045224625875e26b230ac6fd290513fe1498cf0815702aca9544479cfe2ff21b7cc95168a322c2ac8624864714fca5b425989fe29220f9c07d0646051a055c0ab04b207cc819836f0d0a12e422386148d0b111c678436f815640cc0f982590a7e1a1425c8559002e53fc1b746858ab2005c2814671a7022d82281d39316c107ce28180ab0ece1db4a8d903329fe48440f946319cfe28b230ac01704b207045b24503802e1d9c12c861516ca140c29e80ec8c2b1db4a8d8559002e096430a836fa71e0dbc59a46158ab2546c2be884507aa0f5c9c790c716c64da44198b2288f338045164259a06602ac12c84478d3e033c54e43c7863e53ca175c32705e10966258825905d60f1c143801705262e021e3c2590a7615642be88450f524f5a175c259050e0964342801705d62d0418f9033015615fc42387a10b8a4844088944b16b10bae342853b04b20a1c35888470f42210c3ef83a3002e02ac8198671069a0f1c2e29211258204440d8944b05d62cca12cc4b112ee1854223857502fa005c12c80a90afe21143d4851f16dd096600b8735015640cc29d86b1108a1ea440e825901521f54343847906961164750867b0c611a1e35888450f5214ec3ea834b0d4e3a8212cc68d06de2cac12c8b3c8c63033c7a042598296365409484d304b2267230ac4470aea1dca223c4b10c2a005c342876d088d185634280170c2a1564054857f108a1ea431846158a7615f442287a91c0a) (ReplayFast.packedGroup 6 0x27604e81548307156429f857b108a1ea49c993150ab214fc2bd8845218e3e74399838d03261d040c18730813b258c04e83dd099a0f441fb85170b550fde6cb88450f524e546cb88450f5209fc6808b8107ee35421e8c3d90a7e365c42287a9218e211c3d085f304fe136a1e5cd97108a1ea46f2862b07a2327c19f83ca89b732b45c08d17071a347c86a87410e86028407c86d30c7e26f47c88c7902f22c12266c53f075a098c7ce94830cfa1bf428b8b7287bb15c40a5845f07ba1cd42a885350976133428141c189720702266c01708d214fc3998559075a098c26d8f9d290615ec945867f0d0219f442289070f5220a407f851f099e133405186c30b861bca1eec3dd0a07005c2d543dd802e14fc2ac83dd04c6200426dc5a916d50f7600b853f0b522dfc1d6853f272a16a43d387a9217e2114281409d813a14fc4b184db0c360f6431283dd071a365c42287a9218e347c3a180a10c7e164c8b2862b871a14fc6cb8845218e1d0436987a921aa03e442387a12ab2327c57989bd02f2319a1eec53f1706365c33288450f5220a468184bd01fe147c26680a111f902762b8814b07ba0272312c3d90c2b14fc30a461b829615c4115809d07b217ce2ab939289b715c44b1814b002e027413a89510a7e1564a41939d0dee17cc1c684db166e17ec5a345f3969e17ec59f45e79856556461145e381fe2f4a2ebd45f17a916be31c8701168108861108f5e8b2755645b7458f87ba1de214fc6fd1e0d02762a88397294a2c5c04e829f0a4b00ec8f143d1a05e2dba168c199072a0b4473b80f90da60f42281c8610ab21d5c2ee867b111632fa27fc793098d01be03784a289d33f2c79844e182723fca257d0691fee04fc79d44a588f220d43ac449181fe15149e444798aba16ba22ec3af0dfa1a0a00ac0fd028a00540d24393866e18342d84015802a1e7215cc2b90f220e4a223c53509e21bba20ac6e711450f7e33388f0877b1bf4979916e87270e14a54436f897a102a191c55d0dfa437c88b92f6860b12f441842db8dda1292147c19921d224c42c7890c85131ccc25e87e884b314049f142179cee061e0e58186838f1bfc0e341ff97c63e0a0f9c3990cd2172c3a641e9873219a42f441e1819e14920d2c6cf1cfd02463898e7e805f0014a9540158a1e4342002c1a52a5615d40558251002a0244043951b2a6e211442387a90f421e2c0f0800502f207a412c8ae8800b021c04880150aea02ac12881e103e60c9ca8d9537108a431c3ff86d31ae616f431f87a921aa03ec07c8d1f005e028408c88470f161e8442187df0aae051c0ff8f910a061c0436a872d2726028c03d864105e2179c47b800483ff546ca9b88470f4204640a38845218e1ffc6b985bd0f52435407d8d1f005e1e2c42187df02f2028c03d830511a21e1432087010daa1cb42c985e705e107cea96815483c3546ca9b8845218e1ea42ab8c5f2726347c86a8d730ffe2cd405080f90c7e1b4c8888f91173609e455d40158122021c05581f3002a06940438091015615d4128951b2a6e211c3d088450f52155c7008bef183604641938d1f01be051a00ac8c103c2155c29b8bef17fa0e7400a41f3812202ac04381f30aae11e4700832317dd07ce52d8c150ab638020bbc119022e28ea048c155010e02ac048903303e61d7c29f82170aae365c42287a905b60dfc8da8177073e336c147828916b60a7439b849103fd0b6e42287a90ec610543b1875f19220a740a583bd0e6e12442578ba904f62b1a10bc76302963234a968ce3077a0a3c1448ae3095e2d720f9c09102aa40cc04380ab034a14fc0f09537108a1ea42238e7f0ebe0a4c60c41e18a7e323460a833504be4eac07e839f0f562f0c3d088b8834b1d8c0aa41a3853a068c1ca81a4812354aca8d8155010e02ac1ec9537108a40cc048838f053a0ce441487a90e8a07a42fb86c90da603e48708cdc81230554819951b0156021c1ec9537108a431c3d483bd1cfe306c68f8d73014218fc3b38c1901220e4488884e104f62aac19e86b104860bb43858711121105560f0808703e632540aa84fe83e702ac04381e119ce085c63081190aae14fc6cb8845108e1ea43d0878b1cfe30740f9939315d62d9412cc33f0d0e1a2a10bc1e1010e02ac0aa8ce719e214fc6cb88450f5220a473f8c1d06720a7466f88f31bb243845b286d3115639dc5e5827b15d507b62ac83a90e0e175c2878f0683c307b40f08155010e085c12c853f2a6e210c85f85f309d220e41b783df1751096641e8c90842f078491e41ed83c2021c05587d719190786055808702aa40cc12c81e103da14fc04395371086211485f87a91bba17cc5cd931f10720d2c33d81572256085a0f0c1e118b1096616d903304b2055429f808708ba0e4c39a85592a6e210c85f882f0be6178c32986250c361bf42e2811121be4e4c5ad462586720e4c04388ab127e232c1488a968bc754dc42190bf0be621143d4855909c220e433d80cf22524e4c315445d8a7e365c42287a91cfe30646cb8843217e156428188ab22de2f1a16dc0ab010e156428b939316b90966a8d80ab010e055412c83d92a6e210c85f8ddd108a431c3d485e30c4a0b6c61f845d18b9189664991b519b90b6e86387a9029618942f982db08ba111c5d48b45053a43641ca802d034918963eb8c908bc702ac043815507b2))) (q (ReplayFast.packedGroup 6 0x21c29f88c300c2177404e857c814740cc0308087000a0bac5ea406180c2028c2ac8fa4814740cc461808680c340cc04384db00c20014051851704ea2dba051c0a32065136ea9580052066021c29b85170b361db426d459ba066021c2cbc597108a00142bf84b905d634022cbc7a92755164e53c806114d5133600284cc8b1f1a7c1e093de8af3215c7654573872a066470486591d95155e1438b7e800b0014a95453d85260a1c5b5451b8a1641aa00bd3af27f1001681980172746001200bc763002d14261eb8fe6802f005c0439495002e021c3b393ab0f52211438182eb19fd028e29b8086802f028c28480170a6e0f62284c50909721a32284c767292a2dfc53b855b2725140e3718c6489ef02a45a244db84ea2e0a26bc6e9246904be033812e89a31bf43808c48877b0cc41de44cd81462f54a618be8893f1cac5da83a518910b0e38382c287a31d3c1e841ff86d607fa182c54306090bee70d82fa890b151450344478aba4dc21fbc14b0cb50f7e0518b8e844302bc11043dd82961c220efc5c503bd088e1b2822287970e5449e4233879608cc7b143cb91a6410a1b6c64919e50b2e22f82ca85673fbc15990a085d752343d4884511fe102a15cc29906360ae2174c6fd0d090b4e014863c85871e546ee429f86da2d92137c29d1bbd098e92d8601287109762ca859707bd094637e8ac2815715d4055817481b303647c941f1843e233c32a81f08347220c0d142258852424a0facf3d1df2135c79641c18a361fba0ddc287151106ae01f95388347012c16c4189833e50420bcd01109ae4232055c0ab005d04960fe82d2815702ac15593cf014503c630c861f02c902ae01782ab014615d405593a30ef102ae15580a30b8a059c15580a30b8a049415580a301561354078833f071e0a749f381c31a7e09a411291f7114d03c605584d50556028c092833f001e0e3c1df859d22d602f405980f127460b54707857527de1dca092c3d70556028c2e280ab0556028c00784d50aea14141c783bf02f20a74092826f0c9e2cec12e41798b3a09bc078c36b01e102aea95818902f20aac0518189279e02aa0c4c6ab01d2062415580a30aea4e8c3b941898556028c06785510e6a15b415580a3077e052ca32845f088d060e0fa84f68303349477c41798eda0f620abc45905bd028e0439032813b12e45e84087813a028c0ab80871711055e0c081790aea1dcc04e80a303022e4425c857f108a1ea442190bf02f22e542ac85510a7e4e4c58485170cda4c7c1a5904902ad05e604e80a303022e44a958763172612e42bf8845218e4bd45c540a3813a0604a95817902aa05e40c181890346145c42288290f52210c85f838f0a7e028c14e83390e8a06ac98f834b22d2055c5e980a11aa106ae5ea8be909a2281a051c8450f52210c41790bf0aae028c0f6931f1ace2e72051cbd501462e920c4c1830312068e2bf84b91b2e2f620c4c843108a42fc3d49395163a2c4c58a86a522d1060e00b81830ab22f9c0e08b1c830714fc9c9857b163a2c645858b13108612e42fd8915217e1bdc16141798aea1d8c0dd82510306062429e9537108a211c3d490c70f4255640d18d1f21aa35cc3ff80a101f218fc3698f9102f106263b1853f1b2e211442388290f422f4c2f18a0703121b4c2fb8ba2830715d41288557030655640d541bb802e060c0dd84b928be2f420ddc57f108a1ea49ca886d1625060e5f281c1163505e65ce817915310606a96809d12c606040c18b950ab21db45c988011715060e0aa85750eda06ec128818317d214fc6cb829f108a0d2c3d4916917a5060e29e85750eda06ec1289537108a098c332955924960ce40c183ca84c714f4a9b8845218e1ea42ab90d50ffe03e436989bd27262c2a0ddc76d002e06ec5f48263163506ee00b85d70ab220040d5d3931625060e0f68b9c830302744b18575176a05540c08263161a060c2c78bb283072ed425f86fd03561b745d54181976a156400b9393161902b605480a7164502760dd809d030254ac0c18763002e09fc05641bb813a0604a958763030606ec17481c1186d0ba624f82d1a8be308a0c1d52d030302744b181830a2e005c1688615187212e40aa857f0a7e21144148181048e1b4c5038c2685a3145c30a8c070eda0b420c1c09d03060ba461c81c1165d0ba62ac88b127262caa0c1c09d12c6060c3b68c0704c62c7a0c1c18305a330eca2f8c2683070eb42ac86a304f614f44b686810cfe060a13dd3931659060e78386f90305060629f80ad0b3630ec4368c26815b179c61b40a585d245a2051c4bd07ed0276a9583dd013a54b405180a50d9217dc07c86d30a7e1d8c28b80ad21c209fc67f40ad8a2e20a405640a5805e145c00b857308be54b46cb88470f161e84421882f0fbe1d8c2ab80a5097209ec0c08c6515820cfc1684181871e0e9408c87010a1206240d790df0da603e414b8af101f70cfc16a40a598ee15e467f40a38a7a0274a9683dd0a2e155c2bd88450f52431c0d195591a3e43543ff8d730142029405180f901f61b4c31f8f910b7a155c29e857b108e1e8442187df090a190413d86d5157a0464380818105d51216631817915dd0fde08c870109b90f76a95809d0ec654b413f827516fe517c5b543d18dfa206215ec32705790b461c7819905a20dac69b82df090a08f20c9d45f193d) (q (ReplayFast.packedGroup 6 0x77e6ca80cb02520eec188830f06d60a8c15283491ece077a1a4c1cb10ae0d22318c515013e189429f873729fe18c239bc09f0d6a05f43b1861b07520c9c37f87370b8a033c89483f7022219ec14b91c90ea51cde29f863184fe0f7a28ac09f0e6e189428a940707be1db413e86308a2b027c39d92110c5a145431e473b8c8a09d41ef4537881e14da39bc38501fa027c399868986621a2408480050cf23fd407289c28e671db40be41a58a1a0692398c0a9191516b62d6864e8cd70cec43743f38cd60fca395c4271e6d0fce1f991e8844b10cc11246d5866a22ea1f3c2d705b20a741a341f38a9e07ca00ec6d50f460f9c00e47278836104c28342518e02094238fc177022a296a36ac7a30daa10bc2108f2e8dab3c9c21490788b8f4cbc1fe90cd0b8d16ae3888c910b56448436a8cf10e4e317438f8cef0ac2231c66d47278b561c44648817114ba1c7c67787130daa0f6c678471f8b561c443b78c908e271c4464885ab0e261dbc6774713a92a14fa388c3350daa33c41d182b119b51b5636a945f19b51c3e97b86dd111a20ac24245a3872a168a385c3350dfa06961d1889e802b005428681a48e132eec13e8c8484a7094ca5a80228e0f011c90b43d187a21344652470386fe1f9a0b1c50102c509be19d826e856b03f49f882b48df3525404f83de8db3153436c8e3e8de71ba489d902a8c9b1654482464b8a9a48a209fc64b1faa403c09f8efa8c97192c7f181391e39192e09e813b1de106060c0900c86db2b4455394c315910a7e14f864d0c960db2326c64d19e118ee0a6863b01991b8608b8119148118ee0038371821a23341b8835f004e18fc6d7462b8dbe0ef22d6c27f0b590ad614c80fd05690bae2c982eb0ae1167e1ad943283ab1cd41cb86530776159c0a587610a9e0a742d3859f0c6a18ec38b8fcd0a6a3d84263830f115e004c19d81d48a7f18ac29f8a330dc20b4631582d1186e1d8461c83a30d32308a370c171180514fe206862b0a7e1da461c4005800a5322316c0050c5906a600281a883cb00140f246d5800a448a368c00518d11b3e0028be08d93001468846c3800a33aa360c00517411ad60028bf28d63001462d46ab800a3142353c00518e51a960028c748d37001466c4695800a2992346c00519311a2e0028bce8d13001467e4687800a3312342c0051a091a0e0028d088d030014529467f800a28c2338c00514e5199e0028ca88cb700146474655800a320a327c005194d19160028b288c83001460b463d800a308231cc005185118c60028c008c5700146184625800a30ca30dc005186918560028b7a8c0300145af45fb800a2d2a2fbc00516f117ce0028b688bcf001455845e3800a2bfa2eec00515f9175e0028ad88b8700145e245bd800a2f7a2d6c005175d16ae0028ce88b53001467d459b800a31c22cbc00514e9164e0028ccc8b230014689457f800a33b22bec0051a2915ee0028cce8aeb001465a4571800a30322acc005177114fe29f80ff184514fe2b0853f0f4e1eac86187a127fe483c5fa8b9126e651bc559453f800a30c486a876f186d086e1c4821a8a6f060c34493e482c715840b143a18ac20e8418f8115030a45c41a68f688337066ca6a853f0a6e156428841b78bfa16444ae81b70e2d156e2c58534833714440cd85598722033c0b9453f8d225352018c3a30061066e2888095043e066c043823f008a02d2043c63f0cbe009c043419ba9aa14440e1821f012a0044a6791bf29760d240cd82bf0b92084a29bc21f29d643da28bc27f176513a6198801489b71e0402588d489ab1c3c34d4029837a00a413544b98d06191439294dc896b172415f44778e721cec0b2441180d610721dcc49509c50bae00294c319790a9ea119430818b031451786dd1469031636f80c48117022c508427b854e1b4c4208dc9215508de0029236846313a4118909b085e4212118c43311b108260028acc83db08c406e80e51dc501be1f6806f226d073e0e78af10dbe2ab20e7c6dd0dc62ad20e6c005260905568598164823f159429a40ed87464c7a055cc1b184a0fac608409f800a047a030c0050d2900be23b887910f642fc3ec934d0ea900160558061000a00bc0aa93cf206500be04f80ed0ab200bc0e781cd2726200459241cf813e03b42ac802f10022ffc1498c22813f03b4a959033029600140aa853f0ab215ec421882f005e018406785c50ae2027c28b81cf11ea00040f684f1099a154413d41ed800a1bbc0aa41cfa7262c9a04fc00502aa156401780610aea13540f6809f04f61714088857108be052c39a85510a6a12ec37e84dc813f033c0a5841112ae0fdc04f8bf681db00bc0028c27187212e4076886d187503b6002802f187212e429f8c2702aa15fc0768845165e20a428b82470da612120e6c0610a2e0e444548d96813f087c1c881cd039e1964426809f02e900be2d6820909b600bc03080050a6e0f6470093ab0ab61ea4422857f096a08dc9d680f6841314fc17585591bf9027e0a583b9043e0e448888377016202bc1518209013e008a175c4db00c214dc1ec8e010ab653fc17544db8b5a54ac3b68596899b117c91c42eb800a164a09bc2931609028e1458b82813b0cf49bf4087843e0ee446e81bd043e0ee446e9103039e04dc0ee823e80c301848198087013a54ac3b685ad0999027605185592066) (ReplayFast.packedGroup 6 0x716340857b0d5615848ee9170826b005c303860504c504ce1ce83a318ad04b60888317025a03cc27a85550ac61a0435591710f6e1f8c0c782f080570be4039820129221c7400b92a505e900a600b82f9005215ac0398875047603cc0964029802e00a40b3879b09e600ac12d81de80570f043ad826a805300a400b81730ad60be41db833f22ee1354966402987ae0be41a1401785f2005c85683ed00521e6c1a2879b00e60be48a88131038a0f5ca9895108053005ca26871d080e384c22b82f9215a01cc1b880290e6a0f5c09981310b3a0d0c0798397023e49d47eb4029802e513438e84071c26115c49a82f907da101c3e7876b0ba60be41f6813502623d949e794070cc200a200bc40705f206c4088831706920dac22a8017070649241a4840706d6115400b82f90362044418b802b058605c4644837f2aba330a161c171058612fa015cc57189e05c441e8c3c802f005c203836b08aa0d2403982f922a20444015831b02621d840fd81b107b205c41bd829318790dee18b870105e21f84863837b190e0e342a58741104a43bc3a186d316862fec31f92fa86f71f8c3fa88b286370f5c149865480570be403994910f8e453492440178636101c1b5845506920be40d88111062e005c6638c530e020bc43f287e30f721fd4009876119a2314c663811b14aa05c44d38c84802f0c6c203836b08aa0d2417c81b102220c5c3b286870d5600ac3b387010caa0bc41c080168637101c1b5845506920be418d871b06f50e0e34386ab058615ea1bdc36b1e7a0394851436b85f208043474349880e0be420f822504021aba18dc31b261e332218dc6fd0e02315a014c3bf0cc600a2165c0130522179a0a8c21f0b1d01860ba809f06361a9435a8151075a1b0402286d100c215741654151808a027c35a80fd06620e1435286d1263e226444d87a90f421d240a8431b82fa05d41b58349008a0c6c3418061023200521b5c09f0c360dac01580af813e02ba1b5c3270dfe0ea404f80450c721c6c2d883d70d6641921a4c175008a0e0c0744319871e1aa2180d3351b290b2e2e2811109d108de10f8395033207a40638eca84130444aae4105859614fa015c02b02f9036611b820880570d4c00987670eda165c2be86a7013e18941c180450055012688785308027004c2cd834901b219c402486c90ec621a42c84049a92a012206cc3190026166c2c88049070601143424049813e14fa009c175008a0dac04f853f01fa004c2ee804906020c44082809f23a605d40b380d886230cc429f430182ea012404f853f06d60c041988079013e14fc07e816701b2010c010430180261774082c17d013e14fc342810511321ea4a4685a8820b0c443b185910aba45bc33985bc8093027c29f8331013e14fc1c289c30b51004e04f853f01fa0cb403e817506d6027c0ed940d0c9e0f5400980070092494c94a828304f20412024cee904f20a0c0248043020b16f48a485f680270eec0a581db06d60dec8e981050032004c151905f04a60c2c969926f06020a0c10f85f686f70eec0ed836b1f323ba21b5c3d706931de418cd40d0c9e1d8c188c09f0a7e52543644225a65208943958f2c82ef1c7c0bb8c58861f166448f42cb8dbe1b8c67f42b5856a1dc43b48d16856b15f43b386c8823f153422f811e854b189432292430c8109862fc937c848717b43214223814e13da110c0fd0a7d087613f82931755083e91a92b883bf01142c684a302ce4f920e6d36d191106fe2c693e4835b07342d6419d84220c04a0f418f8af61bfc3554045808a027c057809f02fa011439e83310dbe042407e86790a1104fe32e890b031502bea2f863c808b011409f817d015e1b0c3b687630b5615fc0c794ff03be19f42e1418f813e190435888910d3502be09f817d072202bc2e280cf043e254c09081270442536c01140af82fa04fc04f80af0c4a03f41c28688815f0ed404f814b0e6a15443998763048e19b49cc916105961a842ec888b0482142c05880af035a0f74429413f808a027c0a5813f014e185432286010e6a154426685f30976102a09fc045013e052c09f86150c8a180439a8551070a03f42668151031e17ca09fc28b027d050607f863c827f0e2404f814b027e0504364853f0e6a154407e84cd0b5205440c7c4bb0f5620ac1bd4141a79e1ccc13a86ce827f011404f87130d860a1c3b6865a808b027c2348515008a02e4054817d07ae04fc145949f0a7d04fe0228469017202a40be83d7013e527c32240458a2a18c4022813f0282033c0be87630662063c0ce88910d1506760c78299070a09843d394b104fe16420a0c63102fa0ed40a08fa0831f166c13f86c0828304442a48090827f1a9c3648319070a03f413080a9056a1eac0c787a10526199c1da813f1f420f5c088814100f201f42f1820f0ee6212c43a413f819e04fa022c6310a2a53fc02286c9027f09fc36740459b2a032c0be83d5025253fc1dd84690ada052c0ef867b027e0a94022885708321c5420493a4827f1cd41eb83d508d20ddc185830f24de1c3438a8857044606741209203237e543c023813f07c2187c0df80fd0a1611b47f641df82fa1d8c39a8d9501960f5c1ea812929fe0eec0a581df0e1a1c5442b804506ee4f1c18582230d4249bc0ce82412406543c1f084af0c3e142a022c36b054608fc12180450439))))) (q (q (q (ReplayFast.packedGroup 6 0x5204ec455044a005200ec453003a005204dc3eb002900ae1e783d506ed005607b8015026603dc00a865500561d84644402f86621bf42ae802e8057005407b802b190e040c6408c7f0dba50b2015c01501ee040c6408c7f013600ac04e8b430712462445b409d802a03dc04e8a4702c22e9c1fb8655013600ac1d4854f020632042ae856718fe151415c8bfb02ae0a220b0c01501ee19543b58c850206320404d802b18fe19f4252409b8e6a005407b8c7f0206320404e8a47029619541b78bfb01362d0c3b590d92216321204dc01501ee02745238c7f0caa040c640836f17f61cd41cb8653053a03fc1dd85670a8a08ac9c087a70f5620bc3d0844728de0444562816f0676377c04d81d50451040e07b80150caa16340c7801501ee027452387350caa153c3b58c8502060e5c0b0802b1b2a194c0d280f7002a19542a780750052457431a86d882c3063c00a80f7013a291c39a86550a9e1dac6428103072e31fc1d480ff04be1b4c37281a50cda05820d2c01501ee31fc07f8c7d1a3a12cc7bd83751fdd040e00a80f718fe2fec0d281030caa159c0a581091fde102c25984bb094e31f20d2c0f7002a163432a41a18752097a0c7c01501ee04ce643801501ee517c63f409d881a005600a8171002a1dbc099809d034a0274a47948d198104ce00a876f026602740c78015035200ac1ed81a0835321a404e818f002a06866f287691985063e00a8cc1031e1da466a418f813a45a46ec8b5701fe063c015834b0ac214e20c7c01511562ef43b8876919a2508466a4133813a04cc12d409d813a04ce3b78014813b00543b4818f02661ea40d081a928be294404e8c0a8353063c09987a91822027452b418f82e20052099c18f0f62224c3d390bf218600543b4876f21de334466a8133005605c452b8d871bd64d7c9b080bf0dee19ec5de91290db62d5c1428adc8267430c0998014831f1dc400a4133a7fe05c452b412da99e4b7200ac0150eda164ca4a862c813b21a40964015813e0bac316876300c20cc41a98681026606142ac93e7266a0c0437b809d0d0e044400a418584fe004a099c5d7011e06a4314807d07ae3c6a096c1b3005503de14980f7281a04b413e8765177504b609680f704fa2efa07bc28710ee04cc95f812d039a04b4a06876b030a232407b4185825a32ec9eb87a90fe60a344598adf033600aa099c12d16b21714067869f26a61e6a096c18f050e04b413e8b0e825b04b40c781b107460a1c509829316aa4f3c5a986fb112e0714131412d826609f40c7812c826704cc0c790e5050e0614015818f05262d54348813321ca0a341928a7e836304cc0c7828716ad063e0d88133031e30441398a5704fa2ef40e3822c84e704cc0c7814b036230441498cd104fa0a345de8add077e07c20c7c2730056123c2a587f30f52063c3f9842b281909ce2a58273072a0a741f187f30f52431c68f90d51ae61ffc05080f90c7e1b4c16c818f2132122a139c27303620a34554427383b20f8c3f990c726121ffa0ecc33b066506c637d83a3065204cc1588cc0826721dc0a583a304e60764099833509560a040d841d9a81a1cd414983a3078a1dac3888709112e076419090d9005509cea06854f052601d4014876b177609cc5aa426b8db24ab43798e4c805319b41cc80292559098e18f802a84bf0c9c37f82bd26b221ec2869434845b00ac000821f069e21da0e2c62d06fe1f5413e80010f4e42fc8618293051a05ac0e290d921ea29fc3b281c316b208b49608a1283b30dfc3ea87a90fe60e8c1468293050e09f42a488b30056097c0e2c57105a22e1c5548b210ed6066a0c7d3d72a6615d40e2876b031d07169eb8cb91bca32c20d8c5451961063e14980a90e2105861458b42828302a40538b5a826b03f40a04133814e10f2096c287161d01ce2ae870a805700ac61e86ab031e517c626402b805631540398133078a4624a8f8c4c80e70a4c62987650d5500ae0ec86aa805348a405885c6802f00ac00b8407298a005c014804502e900a601584070052089400b84f104620be403991ef1b060ff4000811e80e700ac203802904620be40398135226e033c0108075251900a609a82f900e644dc0158029002e06c4088812d27da13c40b081c500ea033c0a58021017244ac24980010ab507361498cd2838b04440d882f9002e00a4039813524c244dc0fd9135226607140e6833f19121c0c661423ba11614720e6cc57062e304c14c914b198507160b08317038a073411d94310f6e1f8c37f82f0847728ac4488a50839b0c5c19f81cd148e1bfc1e3837907020df416c8a5714261b9c2bc41cda8621edc3f182f1074207320e2c873062e28e42b0943121861fc40e2833f187a219c62a81d985261dac62941c586862fb4273818f8ede31520b0c317008a063c0e2412d85f200a40308017025a15b42f782f900e604d489b812d03b200a40d88111062e1bdc0b082f10fc21f8c3d4889b0fea1bdc0a581710e4222cc1a18719049a32242d382e107522d0c3aa850d2701069621890d51821058609682f90052315c37b802b062e059c0b88021187a02841bf81a5095504b617c8073026a498401480170362044409686f702c228e41538c5682c30c5c17887e50fc61ee43fa823b074e50c40b0850d0e0a304c19f91871911096e52b8de514a108ee1eb88b3148d) (ReplayFast.packedGroup 6 0x2b2207bc66903c103661438a8302be501c0684087810e2132068c0d1051a07940d8876b04fa2a84413827481a303440f281b115921daca2f8ad081a307940d8876b04f22ecc1c6807d066e270c13a405d82f2428a01ec03d00ba07940a880d880bb0cac0a8803d0eca06c201ec0d1068e040c07b81e5036200f40999409285206a425f871b00ba3f0406e9064826700f407b81b103ca03440e9817b03c604cc929803b08260baa0f1c5011225074e01e80f72a2a079406880cb28ce144c94a813304821404207891103a6077a01ec0f703620794081834701a207b401e87c5035212fc38d805d20c904ce0818347097e1c6c02e813283531594280853682f73e8434790310a02103c1b940f782e64a24113821f02fd037e0718f8c80bb094414684d080a3033408f81a90bbd00f608180dd01c6034406f803d1f7a144c7b9403d81c61134224844300a203dc7b68f6f1eea519c03292950b72009401e8f5b1ea20b2442e911f0f7e0b6408081ee80a3110c224844d01ba144c01d92531f6e3ee47df805d00a2179435985b91f66078c75382e081bf039478c81ed0b1a54040f240d1811e040c068816b00fe07b40bd83471a62037c78b928d1e260ac41428f191e363c542c483b90dd90346068817b83ca036410f822702f50346068817f0362087c113817281a30344a8a93cf02e50346081808f01a20d04332852903da15341a7807f1e2e0d2478a434f8936534435f4349854a0a1478d903f1e25034604781ed01a240b424d83458b1a0272068c3470d76034431385f90bbd08961128ef683d702e410f81ea83db0d1c08181ec81ab037406a8f7a86670a2c14985fa86571d940bf4325807600fc2cf431f8aca0bac89d91c085d7159437791b3235109d6175827d051a2a620ddc1bb050e09f458941bb968e09d45d541b1920206c20bfc17f051a0a441418b4c82ff05fc145829314f905fe0dd8ace82bf057c149828d15dd057e64d82911591016e0bf85ed00b618bc3e4928f02be4a7212ac62f00b617b412a8870863b01ac929431b8c020c6c5b282930eca16aa18dcb5b060b0e8c34c4273866e18a413980811e350c062a686d9245210ec81542f3917a1ba427242f1a8c6218a16ac2d528b64b6a147c695051e292c180831b14d20a3c52582f1060a285ca4a8a2f067e003c179431b8d2a0a3c3b78a4a860b0a3c5258695060a1dbc5344305851e292c34a8fab06031dc453342f9a0820bd619d92ee851f1a54149828714ce285c147876514d50bc650282f1051a292a179c27f14450bc650282f10ee21a52178c29114cd0a3e34a828f0ed60bd2147ca6907460bcc17c8a5914d20e8c1788a3d051e224c3ff8d730da618fc44b8317063a2a44502428f8ff21ec42db8d1f062e0c74050828f14090be617a82f90cca29a4050827d051a347c5118a050f62087c44988cf018a1ffa17cc4750d290bd61498a6685e71b3451742f194d207641468a0483630bc40d8845a85e306c456742eb975609e456442e1883e184a16cc41f07dd005621b801485a310e400a42cb8c1e0052161c4ad00290af625b8014857310bc00a42b1885a0052153c42900290a9621380148533109400a428988460052142c42100290a06219801484e7184400a42538c1600520e3c0a9038d07560ea809e84870eec129413f8ad204fa0ffc35b03fd04f609e852680b7016c12142638d6e12d212fd3d9093d030e061832a84b71d8404f423181863f32116c47705e508a607e811501221434aa641fb843e0e441d9837680ff01fc00a41cd8fee0c1436e8543069620ac44687408383007c38691752712118c46d41a9898a0b320c0c1c12662123427c8461126d01360c081a8806701340e680a1213210ec01981fb20c20394114404da13210ec2ed84fd009a1472112c0dd1dc1013602681cc81bf037c28c41cda132176c27e843b1b21013602685db039a100a0c0c13d0301073603b804d012a008c0168d83213210ec01981fb0bb613f424081cd027a08940c04229805a01346c19099087600cc0fd85db09fa01dc0f68ed7012a008c2018481044a07340d4422581e6422a0e6c159033204220e3c0a716c9071624c8d4c836f16241dc41b3890e2ea20d8c28d052209e45d8406380c64e2a0d4c5270301069611884570029063e19b818e827b04ec09e8eec831f0cd45674185841618a2063d1a50ff6188a061c54f013d02be37c86ce810f087c32f80870186031a030c09f02fa01840c280af034a0f7c3b3861b075e063a0d2c09f02fa02bc03083ad0ece186a057c1a9030a01840be809f034a0eb430d8763015e18920d2c09f07be087c0d282ca83530614030809f0d6a0e9c1d483a50cfe186c95f83de834b4cd469f4185813e1914030834b02fa06140098fab0c4a1d8c30d83af075a19fc1ef80450b8a18e4088855d0dfa029431e41858ece186c1d783ad0cfe0f7c9e7876d054901860be809f015e18943b6809f015e18940be876300c2186c1a9867f008a18e42ae931f0dfa226444d87a9222a06141ef80cf0b8a0f3408883f709ba19142879380831f501c33f40c9877e070ca6a85110336032406181670cca52f43f6831509524d9c18781b683171b7436f8c2682c319740c5847729f5055e23e818a82673ddc071906481bf039406f8f7082070cdc36a40f781ba038c7a240818102)) (q (ReplayFast.packedGroup 6 0x54ec460834320c10afe33782bf0c650bc616981e1087e0bae0a090a30e46426a169c5f90d7a03da15cc1e10196239c0ba42a98d7a4402142c03b03d209e4914806523a217241b8805083ff07bc02b9292837b07fc0de8f25050a3cb20dec1ff054e0ae483b416582ca06f4169417d848205f2152c0a71699053e0f4814f21e505460a880f70a5625520a8c23701ee05441544141a14242a41589088815b050437180ac851302e404b90bc8197032c83d9077054a4212065c0cb211a0a2484d40cb850a0ac48494045819601120d6c1ad00890b86325804483cb079402242dd863e011216cc2f100890146028804485970c0402241b7836e0112135c26b00890b267cb8044837f06fc022411f823e0112159c6d90089058e0b18044855f0fcc02242ad89b6011212cc25900890a664528044852f10ac02242838bbe011213cd02b00890916122804484eb16fc0224273892e0112138ce4d0089094671f8044849b486c02242378ac6011211ac501008908ce3b58044844f1d94022421d8ec20112104c7710089080e3b7804483f31da4022417182e201120f9c58b008907be2c2804483db153c02241e98a9a01120f1c40f089d07862c68044837345040224175868a011207bc6290006188a073c21307da0272072c45f0ad20582022c04502e9034603c80e52a4100be4fe8a0b141a0e1c36f802e8197140420788f50196033c0b380f7035a192c71f86d9008e239203ac68d00ea1d8464f407580ea2eac346876b04fe326a03ac68d0e9e05cc03a83f7019e171414b858d022203446208327293a325c9ea94a103f103460b985c5019e0fdc10f83990e6a53fc288865305ee0c0c64b878f08fe042437e8fe880eb01d464d940701a101d6351814b000201d4645821d077e087c06785c502221524048943f17fe32741cb91db0ca608dc1a3808f04e62b2203ac68d00ea0872068c14b0d1a1dac3b28c9d193e0004068854d0cca48a471f811f2132011c866945b292a2ffc1ca90b107cd034664582c30e6201fc5d583ad0d1a03440dd876b193a347ca4a87a70f5a2ffc85f879703b2039ca078c40835b130c4af41a384fa0a4c5f24191829e0534011417d846611bc0f141518c52000c8804135a43e4a1a096c82d000618a2057c3a71a31027e09c8f5680c316ec0c8404582fa027c084813500c2011428283d706623f7a055c4c905a1015e0a88003234900e60d18402802716042434005857a07ba001c0050b1a02ac00285cb0b92015c0f085cf0b9a187430f85b30c961da43b0801320f642848308e95000616ac082809b072a0be464d832118c5000e00181db045636943e188030f82219483090a1055e00e484e8e95015e0fc439286dd214619443ad862f213d02be323809b193a3094190839505f23192009c64b0ed2000c03f909d20f63cc40dc94451ef50016055861f00ae172c30e8013015e0ccc3b18004815f02ac30e80af0ec607a40d640af8b9218743bd83910bd202ba002c09f000a0a2c32283310a3502be009827f015d02ae30f80ab0a16080a055c0ab03c217242c6909c8157187c91685cf03c2000c0f685cb0c3e173409682030b92192c0f9861d00ae4284157907b1d2a1dd400082090e4a428c12680ab25de134a104c6490c8e1b7444441f38b921734101864b0b9e078400181f30ede02e483d81b91ef5080e0f085cf0b92172c30e87730462000c08482b300c107b602b81e120c106e6239817f846a078a096c05703c21874096817f20c104b630e801300ae17342e485cb02fe04b429f8a910c9602e423785aa825b18742e585c90b9a173c0f080130556000c32582af055a16ac8408ff508e604b47c0417f8b1a004a0aac4e102a9015e0f685cf03c208342e6817f0006080c2e4861f0b32076c79881ff20a6427446f87bd10a2015c84f849b1f8a06e472982dd0be2471c85141ffa0f63cc414c908c83db187c91641e183c2187430f81ed03df0b0c2d541ed8b92173430e81e10c96004a0f2c2b90b1a3ce20f1c31b1689078630f82bc83a7126c00e41b18a8a322a040c08105963cca0d4cf39054e42520c7c2b9210d05fe00193f700723c8a0bdcb470e1e2d220bcc0fd01fe30920aad09d21224f7480941518d7618a209bd4751a9104ce10f839523b615ca075c29d01d6070c2b78b7d010a40e486440f788be50ec6e7824481e7174c13840d983ba0552043c0f3144900f60b9803181b205f4018828d050600f40bf945f0ed62d3a01ec03100fa0a44146817d01b203440a5803d010e03dc42690d9026e32ac2a783f7073204ca09bc76b180a0cb41c289c281ef0344a03808700620a4414680d1007a03dc655408781a203640a5803d1bca1ec4449808702f24362043c0d1280e03641c680310522034429f832d04121712018c17d01b2034401e8031010e04dc5688de50f62224c0a8817b072a0db20bdc21f0776052c1bb8179a63621320a8c29d29862a9a09bc54f07ee0e6407b813383fe1d3207bc0f707ed021e018817d02fe021c3b58ad0810f517c06c403182fa0364143803106560c145464031852603440a5803d043e04cc14e869321b215dc1fb808701422c0c0c78031026d04ce0be80d10526036418394070a7e151419494c316061d843e6813681b3034406c940702bd021e1dd83610e72021a06cc0d905060a345a340d981b2) (q (ReplayFast.packedGroup 6 0x22e07481310232045c52282030232045c5219495144e022c07c813b26b61b4c0bb8209022905dea1f8fab02ee284400d855313fd022e5219495144e16d49db90d50c7e1b4c3d587a128de27fc19f8a910412022a0d9c285037104c6098871b03650ae682f812e84ab4f3c12a42b1841200f2081c14b0206047a131c1e11e6109561048172841f08d49a34103841e14b49978102841f002c00385a08113083c0444239960a50c45044023810a020c01140ab80fe0af4129814901561cba11bc55f022e03fc2a284b90696069caae87250149058e1d7816283f7516c76a41d382f62d3a0e7cd331a760ac46a2403386fe00ca0e6c327066a3112072c5f903d20b8422f86b701ca0b6a021c043071507061f481b8837b2e041438cac834f1eec24241a590163e3c07292ac82b3078406540ed8dfa0c8c0e6813b25d1031e1d1854680ef08dc0e04033871a32aa00dc01b00ee076c92f8033018e3b7c1eb803c818f01ac2c34077803607a40ed913f063a0afc0ed80c70037076c141801b05c248c403b401b83c209e40ed92910506076c04e86bb003502ee015817280ef09e40f4913f0a260072019c1db007a076c076807702b2161c0638033017505660ed80ed03d201dc063913f03c2494c0d2403381da00cc12a40ed84f23d9c1414095985a01c4602925d0f7222740768c3b044e0a4c29f40718412078429f8179021219e47fc827f172601c45fb809502e2031204acc250d4604240bc81f9187611749b983af185a073c0b1860d00fa023c3148eee80e305c4062886903f230ea036c6df00da0cf414881ce80db1b8c036817114d101b6114850280570254036950f016a011c15f806d2a1e05c410492050172080c04a80b5008e07440ac80710b0618ec10f92030b920cbc1eb81e100560bfc026415983de4a9c0d3801c80e3098c0e9406d82e201b4038815900ca14948e8869d05710566038849b00da120c07ac1e1012711440de407180da117c0f4817103de0a0c3c380710766082431d80f523c614940ac800b03f60b042e4832f0472080c04983d507ae3ec431a8abf0fd644d402642c180da120c141817103de117c3c380f50a4a0afe0f081a4847306dc845820309fd07ee101864c81eb0ecc038823922860ae2036c17105660b8402380f523a201b403283d703c2487c02640f58c76213406681fb01ea047a15cc3b302e20e4405891730cb24f8406642a9a00e0902153c3910581027ea9080e3013d0a0619f810884d30694443809c84c30a2c5a3425585c2388c0dc424b8bf203da108d099047d03be077945b235a010c0dc420184fa2f9a0f3c0a701522d8a0f2c83d038d07760f785348367078480a41a990d6198438b409f9eaa027c76d40ad815a3dea0c7c1bd0e0e0272008c011083a40742ca83ff034a543c01d82dc83130f4c14480b482ff080c0b9416d897a03fc28f85450d59055622f81ef05b60a0a0a3c0ff051d04563708c6b022a29b20a0cb7d05a900b61c8821f047a00b4888863f0766437400740dd88f654f206dc47102fd01be03780dd054e078484e406f80de036c84840dd80de3cd406dc1e1035101be06d81e100dd036e06d80dd028e050412882e1008e055481f90a682ab0b8422f81e909c6040a0a3ceb91cea173419741418282051c83f81e1031d051e443814101ba10640a393dd0f02202c7fe8139202d051e40590a6828303747948f3f0b9a0fec2e6954f04a1037606e81e11e71037614080dd028e055444380db02810556140840501b6137c0aa8e9f023d05563c083fb0b2a05520a3c2812139050674f810384a2047c02384010b3216541b440dd850241fa063c5f908be079c92f82c880df079484e405d9f4e411480f82552085007e0f0801f0572017435e815080bb007c15c85c905521af40f781e1254e19bc101800501d2031c02e816702e5007e00f874700de05040b6406f85a6078417b841911ce01ac03c8103003e1d1c2e886d305a607bc0f981e10c7e000400292870112023c10486b90dd61f7433c906f007e148433580270d8e087c037808d211613e408881470f4a220439782b101ba3f0a0b6c2d303c20bda0a0c06b2a461072081c01f0e8e0b4c0f981e100023a542e8953d0dd60694363806b211648d43d9401f803e16540f082d30ba60694035841d03e618fc0008027246a040c27782eb01c602b2081c1a5246a03543d980e31e9102b67bc82b11f09023618b82110205007e15f86b90466082416981e105ee01ac00f92bb0119007e17b88e7028201ac7098607011e022491a8201031222fc0b980ad03ba501c00f806e815b19dc05686351ef644bc130408d83c207cc16982bf041208cc35c82f711ce18fc000816d05ee01ac04782c5250e48d4473863f004e05cc960824b09de02341758261058606ca130c2c30b01092e1258d95060219820b6c1e1028201ac119822704121074189826102da09a491a808f250e0bac162888f062e3ed445f82c309da01545e4416d811a48d417c408d811a50940449235064a05b40479287058a0c54180c88f06850be68a4835922050afe16981e1057e0bdea9e81a485e339aca9042bf800a01ac0f981e100020bc418984f31b8a10d491a803f05ee19d415f84ef06be452440342f786260784279806b1b8a10d401f928703de07cc000820302e6052c2778d9502de) (ReplayFast.packedGroup 6 0x4fe413e804f17d231ec0cd805b850e2e0a027c025006e01cc074403f804a0dfc01b80e90466089c03985e0804b00dc07482330412089c158803f004a013c657916f075a226444d87a90fc6016c602805d19261f549e8834d01f206bc3358c4680bb013c104823300b6301401b80e9044e32bc01f916f11321ea4012866505f2028428f8c9c80b708240278233006e03a41138caf007e479c1de404f804a001c02783130cf600fc124803703c2082414282270562016c0cc838d03b20bb412f83d101ce22643a980791f3e327c04689c280b708cc10488bf08fe4eda027c03f006e03a4104805b075a18ac02e804f17f90176012803701d200fc02d916f11320ac40cc82ec80b700940f08209000e0a1411382b1192a525401a8c070c7e06640c482f8809f00dc074855d000e0a141c687d5006a1e9c31f90bf26961afa012c03704660824027802503a5013e1198209044e013c0c98cae809f00fc01b80e9046608248b788990f5240bc6ec8c9c807f00dc07482330412089c158803f009e2ed45868bb3292a2e140cc81d905da097ca55404f807e00dc1198209009e05ec5a7404f806e07841048007050a089c15881db0d46013c38d83d121560a543e987bf00b60aac0cc8061208d016e11380370e36078410488c1068641b2027c1ef0466082411382b1060205cc08480c8807f001c142803f0d221f3c12a822b04660824113804f094232ba027c1ef006e03a437e81e10466001c1428227016e06a406f82c0807f08ac01b80e9046608241138bb52a0e2ecc0768baa806f00dc003828503c2531201bc20902e6001c1588085064100961198209264500461138010802f1cd408540078412001a009c1ef008e49b405a4007800e004c00b8025058e3e3c35f849b02e900960f081f30002356415f809305920b1435e86bb0dda0b8484584950172130406c401782e6004c0b381e103e60004158809f02120ab415f8093002e1bb40cf83dc802f078402e82be802701949559235008200fc009815909361afc0dc801e800f07bc0b981e1000e005c0b7835906ca0efc0128135009e00dc11e81ba806f558401b404f89ae24b4493866504220552012c1e10a39005e0f0851d03c2019c8bd9235008200fc00980ad01c61eca009d23503c20172008c1e50445001e0f08011000e005c15881ff0126082c496805c8023005c00980ab0026141c00b86ed058a104400880208027005c16282c908ee009400980b9125a013c12b84c103c207cc11d4013800e005c15880130416016c275805c80b7005c15880130416106c0868007058a0b2423b805b036e017610486bd02f9016e15880170026083409a81e1006f035409d40138042005c16280250836043400382c908ee12540db81f32116130410486bd04ae05942378012804b07bc003801708360dc4072400783de005c162880b207e3e3c0f4800702f2009420e845f255a04dc0b040258412005c40581e908960b146ac81a50139005e00b8025006e06e4170866509ad00de00b802502b2005c03581e1002e24b40128227046602b4104801f0112079c0e380c7044500960f7805f087e010401b4017800205d415f820903c205cc00b810304d1005e0ba820902e635640f081f3057e000420c841b002e1714012849d125e126c1ee80472a8207bc1fd81570301009615f909904260ac200bc1ef02ea08240b98d5903c207cc15f909900020ac40ed86a309e2059c09488a1023e086406e849307fa0fec45a928d002e0d0c03780250b6614cc155805d032a1ef4428805b01b63d247c28f6b1db6398c7c4405b8562076c84f8fc520a6016c850417b871a05ea075c33b01d5069614281a482fb122c0be418183d2060202dc5c100b5032e0f080ca82830a840a0405180a209e202cc2b100b1063e4b4818e843308641584133878204ca190c23511d1057e158815e80c708d4031431f8562476218ec23510410c560f6848886270a1481641f183e20ac2065c44f0195078e11a81e2856b080c15a4305846a1ff2180d3fb05610be68b282b085ef08d437a42f585622c12177c2b116050bae1588ace85bb0ac454442db85622bba16ac6c723210b4e15886288593187415842c58c2e0ac20bcc665297a0ac20aac1ff019502ae35d81548137309c0ec8b6e80db03fc177404980920aaca4a81790cf20424371948d0f5620ac1c281a707b201b404d85aa80db0e140d383d9291a1eac3c587a10f5a205c19880ab046a3fe2024c2ab292a05e433c810919ba33fc198854905222bc403680491fce0cf4632406d855605e466e84b302120cc4155806d1fb9026e2658ff9046a026a0f5c02b03d504ee7cd8f9502763ef2161c13b1ee50b0637e90a2850b1884158423184660d52079c23306aa066407982310482322c369837501fe06843358c3e81e7103452482330b5603cc42b82a107ee05de13f8ba881e7103452481990e8e04fc61f801f0c32322ca3f84bf046a4d3c0798820827f0e5c39a82f50ca5004e0098581175104c6141845f03d207bc09885fd0c6e08b207dc38f01f50276141850700ae027208ac235050600742fa81148263489c141411588be0b2400e813f01ed009e13c845f03d207bc47a841b00fe0af400692351a7634f49bd88a109e203bca90400d84e209e42ff845f03d212346d8863f001a11dc01384c10999)))) (q (q (ReplayFast.packedGroup 6 0x1a62024c0e5015a0e2410e813700925574088803f0002171405b404981ca03fc0d4851f0f561e84a3782eb0f4e20bc85f83170376069414e8049097e111c8b781111bbe02d2024c001016e041c0e1803e806b03ac2e2401183c23fe2006c40f00920912004c2bd04a6078484d40078c125312002c07f02910006003815b001205cc0fc800502b600d4101800d04a60af400081e904d601fc0cf80f71efa135c799400d82b60014101803503d200041ec826b268a18fc607812a800300040a883d7001a0acc01581571f15003628e84d700190006101800103d20044138819103ca05dc0e7401180220b6201ac0050036056c05080a7006a0af406b808d05ba48fca1e80cd015600349b982d8806b00d400280a7011a0a64101809c806b001405081b907d2094c01a807f05a100d60538811102609cc14b82031705001605c8005081a07e401681c70152029c4348073166a09fc58893731bf20b4c0478080805b0014013c1e11ef500260038008801f06f4149846a8013009c206800f03f2002412881b902f6067c0bb95350506222c21d81590e2e00561eb827a8013003c0ad80090c7e0b8415982cb04f223d4021843f05e60f5c068813d0449002605081f90012303c05182b4801f07e400780a90172040c004818b1efe00d425982b4801f01cc00481f919e63eac5b24007802a009c032840d001207e4003400982c6003a003c00704da009c003815b001207e40358cf3001f4d141ec400980e62f24a1081f919e5001e013815b0152001c007802d07b208d420781f9001205f425992051ef500b611b80db04fe2f4a007c0070a92009c0ad83b300d60f6408b8091012a00b40078339067e07aa035c16b0766087c1c8840f00d6083c132810f05fe0dda035c21f0722074401581810baa042a004c1630255001e0548027262a50fc3d387ab218642fc3d0800903f201ac1ec85a500de22ac00380b080df07e40ad813b03de02bc01680bf12b2083a035c15b022e546408d85eb03a6066c09d4009a18600241ec823721960362004d0c302b608d42d2840f02fa02fc902800903f204541d5815d022207ec1eb82c31ea9019600a840d0722009c032830900d624b40e4406b80fe0014131406580fe00140138263125a0194065806b003e0222032c1850399009e0ad817e802b10340fc820300de0054095945f02190056037801b03f208ac013827528be525486180150136046c057881501d1005614b881302b601fc15e8253002a0b4420283e904f202ec0dc402780de07e4101839102b6009c07482371a05009e00d8b07004e08d447a840f0176340c0dc80ff03b63d540718fee804f01fc15e8263004e01948d3815280df056c14c8273268a20440748163000201fc03782bd04a600541688263080a0fa40d980ca80df4d14074816310d2117c00d820302b60bbc0769373067a01bc0f080c102a23d2c72c867b229e0584a128d9083df02c4114813a83cf06dc0ff41cf88be07a411a81b909ae0074271807f039d07960db80570945064622f82e1255a09e49bd80470e4e06420edd159009607ea0dfc075168d026e579809b18cd01263ad81be800f001c02441bd800e06f20e9c007047100ce0038032839b001c15341c9800e0aa20ddc007039906de003824a829f07bc0a74151800e05420d4c007054903de00380f6800b001c002412d800e07bc09641a5800e0c420c2c0070309041600381048347001c110419f800e19320cac0070345064e003853c8317001c14f418383de060a0c4c007045d06060f792a682fb001c232417b800e1e4a0bcc1ef095105de00391d682eb07bc16f416f83de08b20b2c1ef05c505860f7878682b3001c81b4157800e383a0aac1ef22e904ee0038c78826f001c656412b800e345a08ac00717cd04360038d008217001c3374103800e19d2076c00718ed039e0038c4481cb001c64d40df800e2daa06ec00718c5036e0038cfe81b3001c5e840d5800e33da066c00716e503260038a76818f001c52040b7800e293205ac007176102c6003853e815b001c5a640ab800e2cf204ec00716fd02360038b8080e7001c2d5406f800e2f92033c00719550186003877480bf001c2ab405d84fe2ed202dc00702ee16aa02ac00705260802027d40b0dfa521a01fc007059d00de173805525f21fcc369863f01421ea436b8f90804b08d40958416802307bc22f81e911c6033431d811f09c6130414182cd1b620fe405884d70229001e008800704120174113825505f50046027803f056207640128335009e0ac40cc803f070200441e482ed0fe500461048d59044e0e6c0f8825e800f00dc07482090172004402e804f007e009401b81e1000e0a1411382b1066a3dcc7c2833b0e363e342d787232765013e012803f070200dc0748073009e0cd4012404f804a013c02d839f007e0094113818b056d013e12a805f009e016a02fc27d0049016e01f8227292a2e52027c04f004a08cc11382b1183a225c172839d03362fe2027d495007f08cc113805d006e03a401f8c3b06de340a01fc02504660824113803f02e6017402f804f00b5017e01b80e9044e08cc02e8025066a0dfc63d88b71a0501760128037107a03a2027c1ef05620a7419d81c9006e001c73b866b062619940bc82d523ee21340a78242807f0094119822705620dfc01f87a90fe6) (q (ReplayFast.packedGroup 6 0x436485f916f1751000e00980230006006c25f80170a8a03fc25e91690f4e1eac417882b29460fa400e8405001e157426c40178066001a009c37f0006004c00b802101420afc00d84bf001a0fa40b68074804335440064017803e0e241bf838506f20d341a5802302e6006c25f800d0e6a001c58f8b51263e0e4c44d8a7d0fc606bc5988017006a07547a1915d0041004e1bf80230036001c01680a90966004c01880b9004d00c600d8007005a12cc131807d06fe0e1401181730296000c00687350062301c56990d906760a740cc81d5042e0852018c01b097e00b41bf834b001a4c7c44c87a91ade01d2016c37f070a0d2c011801b097e00340038c9517fa0e4c0798ac6804708740064003801a087400140138e360f440f090a280171bf42ae90df014a44541a5936e8007001c149801f0036003439a81ed000e000c1318d590966002c0f084bf012605cc0098f3d03ea1bf40b382791929004e2e686030e2e169c365816f08ce004c0e2400b800e006c25f800304c612cc6ac801f001a07b420284410bf205646a0800b192a157437e8f3d061e1c5c2d381650362322c22c92b68007007c00d84bf001a1cd40f6800700061014220815902e63564005851d019e059c84584bb004612cc64a8ba90aba013a011d52124063532005c00d05c219b428e8173019e00fa001c00100fa000c500800b04f20a0c067831e8017007c0038ac7015212cc0f0809300b23dec2518047237d000e00d84bf00fa008c37e800303c2006c006873502e6356400582790262047c07781671ff604e480a400b81260fa400f801b11c2063c005804b005a0bc4069402d803612fc00384b301c205b4645402395a6007c30c801b097e00340038c9f06de301c01180c30d2e0172011c01b097e327c1b78c07001a007c0018747030203c415080f5001a006c25f8c9f06de301c1cb83e900a600e40b68d51014e2d4200fc007057a01fc13180070012001c0f3808f125a0024105801f005a090401b401b800e006c004801b02e606dc02b81de803708d400d800d02e600f4018816902ce04a40908343068e096c0228207004601541cb816b01720c5404b8289063a476c42b4045803608d401e81730062059c0948347009a0082018c173003601240228031046a027c026c40f031d0116024823500890126207803d062e05cc11a801b035a01e4003829304fe00c4042817900b64d5c5d5403d82e6006c0b58235001a1cd4026803d00be01240418085081e13ec0d68179007e0e640eb819d046a25d2024c04900bf05cc11a81670a3a05cc090812902ce05a401e801b02d6003439a81ed010a008c02f80b90132025c1cc81dd28b60f2c297405f80d2409401f404d82e600c40b98235009a05a40b381270252048428e86190006006c0b58235001a1cd4222820b010a008c02f83991012075c11f865700c2215c0c6841480c3075c297824f2541017e0068235043a006c05c8055a04a0622026c61902e608d400d800d00921114102820b010a08740d6818302f244941dd830b2a1e167c01f4049846a0134022c259081e076a01bc0a9014e0c6c111401b801a006c01b40338526098200dc04502fd003601480610002012400d8a4f0066015411a92bf081e05f40b3800c80ab006c019800700aa087c28b4055897e006c64e80010036293c0a5803306de30143498c47064e22dc08c8701069601b2024c0010036293c0038061078604b4004401b800e50fca2f8c8b00660124a2f801b28be12fca4a8bff03d206640ec8c41064e046438088d710fa03e4369928508be05d2024c00128be00dc022828e8037006c5644037800e079c0044033800e0a2c0148b4728be2d3a014c293000f001c0198029006e0a1c06f4037a36a1ec44498d2300bd00ce00380e528be019a014c029000e0cd401980b10cf2042408281a3292a001406d836f1ff208d425f40338052001c019815f236a03fc3d8946f1126348c1774033866a001c0198001236a1ec44498d230192052c3d487f307c604ac459819501da04cc0cd40338066036c2a581d901ba0e7401b947c8053000400380330f3e1e843d487f522d21f5414780e501b601cc0a5827d051a0f8ca4a80d905b6043405881330325001e0008049005202dc072821d0a8a03fc09b80070f3e1ea46b78e7f22d201cc058834b048e1b4c44a801b034212fc175806b01cd001e014804901ca07b400387ab1ade147c0fb8072800f000401480e501fe51bc1758049016e087409b85451056445402a8065097e01ac0dd80050292051403c8111000d01ae0cc814b07320eec14e81290a7604fc9e3818680cb11e42d180e6800f000402481990f1600a405b821d026e039407f8545046a0194369813f01ce1bfc003872c80cb08d43c5882b099e12eca7c929880ab000441587db0052039407f8049045606940588149028a0e148a5836f11221b8c265807b05360aec08e8799032d00a60248335005202c40328001034602c419a81ed051e052c10e810d107a0f8c1d187cd01aa1fc43fa889706ae143485f87a100e602849a08005048e19b415786ff046a122c37880dd07ea01da014c04900521c0c34c828d02220e8c1ce825b00aa04ec13782f48053000419a81ed051e096c086883d0746035444b8073008a00a2024c04903260cd42a280ff0f9a0874007406586a2) (ReplayFast.packedGroup 5 0x1c14780030406003414880010006001c101800f003203a40fc8307005d006690e800f0016000c4de824c802f07e400440138002000c003828f0016080c009400f8002000c90e8007051e002c1018005046a003c009c0c501fe3fe2007c00303f2417c0038003243a002c4de8a25071e0014007804103560a840318718801f001c82f8a25000a519c107400b8026003c002800b10aa1b14a9a81e28017000c009824d0d8a002c00b899d03f2044a00bc0030026002c1c7824d0d8a001c1818e2f05fa080c99e4013800e000c0fc801300120ec400b812f057238bc0a682a3067a0c340e585230632002a00bc003000e07e4009800907ca002a009c013000a09140038005010e0bda009c0050006009400786792a460f940da81230efe0dc42918318801f001c0bf400b840619e2004c08b00020ba42a040058006080c0008007051e00340058135000a0c5c00480f7030a548c16b945f1469001600581350002001c147808f00f2000c07f89c3000a0e341c4879f00e228743d4833f0a3e0284490400d8002001ca2f80c88017000409a8007051e023c00182ab0662040437186791ff23f9c88e833d1ffe094c44880c6800f05c4001c0070526000c03c801b097e00340058013066203f41b781490f3e1ea410d81be8017003c001801b097e003439a81ed000e0e5c12e81730296002c00c8017003a07040b6401d968e06e413b843f008201445d54019801a006c25f800f0016091c03a86d30922147a00bc03b2916010c059801908c6053c04b81751f5a131c1bb81550282081ca9d400b801a096c05380a1003612fc0038173002e2d1c5a8800b022209fc2e28b0c802f00840074013801e004c05080a700422c7a009c0010006004c01d8a29001e01e400d84bf001a2ffc23f851f0f561e8441581490286121446081110da6449412391e280270004514814b001e000c00f800d0e6a047c0dc80ef089211fc7aa400f800e003c05c8037002612cc0134013801e00a4118800c801f001c149800d000601e400d84bf000e01d407f800f002602a42598d6f0f561e844158149090a1ca401383751fe1004e000801b097e003403a836f0e6a29245fe814b043a004c64a400f803612fc006807506de1cd410e81730296003c64a8bfd002751fc61f90d900b5003e001801f089a001c05484b3003a009a001c0070526004c00d84bf001a000c00782470da6069c03a400f8006004c01181730296006c25f800d0e6a005c054800f06cd005e0018007002e12cc01381e1003b003403a837501fe3fba00bc0030026008c0b9814b003612fc0068735192a003e03a836f22d251fc5fe87a7187e))) (q (ReplayFast.packedGroup 2 0x9fc8e38267141d003e00080070012000c0058203001e005406280110002001c0a34015871e12c400b400f8006001c004800b1c5e0054084838f001e005a00ac0090502000a007c29d024a2672004d05f0006002c0028007243a003c0fc8019137a0024512823509f6111400a4019a43a0784009400f8002) (q (ReplayFast.packedGroup 1 0x140078085017a516c1824001800200140078235000e0a3c00480030016080c009800d071e03ec258833f05ae0d741b182a10332385c0fe827b0516) (ReplayFast.packedGroup 0 0x60784000851d00563642000c0090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36154 : (runProg 6 (evenMask 217) (s36154,get4 s36154 0) p36154).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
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
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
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
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h14 h24 h44 h60 h64 h72 h76 h78 h80 h103 h104 h106 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s36154 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,Z7285,(R u1 Z3 1)⟩,⟨Z1023,Z5197,Z1023,Z1023⟩,⟨(R Z1762 u106 106),Z5603,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2614 113),Z6358,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u12 Z161 12),Z3864,(R Z7745 u104 104),(R u12 Z161 12)⟩,⟨(R u24 Z1212 24),Z5318,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1968,Z5711,Z1968,Z1968⟩,⟨Z2805,(R Z6572 u104 104),Z2805,Z2805⟩⟩,⟨⟨(R u12 Z475 12),Z4346,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1401,Z5411,Z1401,Z1401⟩,⟨Z2273,(R Z5849 u106 106),Z2273,Z2273⟩,⟨(R u60 Z3009 60),(R Z6799 u44 44),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4531,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1504 29),Z5505,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6080,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3320,(R Z7013 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,Z7495,(R u65 Z32 65)⟩,⟨(R u93 Z1076 93),Z5226,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1819,(R Z5633 u106 106),Z1819,Z1819⟩,⟨Z2673,Z6396,Z2673,Z2673⟩⟩,⟨⟨Z247,Z3910,(R (R Z7800 u44 44) u104 104),Z247⟩,⟨(R u93 Z1287 93),Z5338,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5739,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2835,(R Z6614 u104 104),Z2835,Z2835⟩⟩,⟨⟨Z551,(R Z4395 u106 106),Z551,Z551⟩,⟨(R u60 Z1420 60),Z5433,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2317 109),Z5964,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3051,Z6839,Z3051,Z3051⟩⟩,⟨⟨Z924,Z4588,Z924,Z924⟩,⟨(R u29 Z1556 29),Z5527,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2512 113),Z6134,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3434,Z7085,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R Z7546 u44 44),(R u65 Z65 65)⟩,⟨(R Z1144 u88 88),Z5254,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1852,(R Z5656 u106 106),Z1852,Z1852⟩,⟨Z2736,Z6436,Z2736,Z2736⟩⟩,⟨⟨(R u8 Z308 8),Z4247,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1341,Z5361,Z1341,Z1341⟩,⟨(R u109 Z2121 109),(R Z5772 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2893,Z6666,Z2893,Z2893⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4450,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R Z1460 u76 76),Z5453,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2334 45),(R Z6003 u44 44),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3181 u64 64),Z6876,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z962,(R Z4655 u106 106),Z962,Z962⟩,⟨(R u93 Z1594 93),(R Z5552 u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2529 49),Z6190,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3491,Z7126,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3799,(R (R Z7705 u44 44) u104 104),(R u1 Z103 1)⟩,⟨Z1193,Z5284,Z1193,Z1193⟩,⟨(R u109 Z1905 109),Z5679,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2774,Z6528,Z2774,Z2774⟩⟩,⟨⟨(R u8 Z366 8),Z4306,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1369,(R Z5383 u106 106),Z1369,Z1369⟩,⟨Z2219,Z5802,Z2219,Z2219⟩,⟨(R u60 Z2961 60),Z6732,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4494,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1488 93),Z5477,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2398 45),Z6038,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u128 Z3293 128),(R Z6951 u104 104),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u24 Z995 24),Z4696,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5579,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2576 49),Z6244,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3574,Z7242,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,Z7330,(R u65 Z20 65)⟩,⟨Z1030,Z5204,Z1030,Z1030⟩,⟨(R Z1788 u39 39),Z5608,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2628,Z6366,Z2628,Z2628⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3874,(R Z7751 u44 44),(R (R Z189 u72 72) u76 76)⟩,⟨(R u24 Z1216 24),Z5323,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z1972 u104 104),Z5716,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2819 103),Z6582,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4354,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1406,Z5418,Z1406,Z1406⟩,⟨(R (R Z2293 u76 76) u124 124),Z5856,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3037,Z6809,Z3037,Z3037⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4546,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5512,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u80 Z2474 80),Z6088,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3331,(R Z7018 u44 44),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,Z7520,(R u1 Z37 1)⟩,⟨Z1091,Z5236,Z1091,Z1091⟩,⟨Z1825,Z5638,Z1825,Z1825⟩,⟨(R Z2679 u124 124),Z6412,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),Z4202,(R Z7820 u44 44),(R u14 (R u8 Z262 8) 14)⟩,⟨Z1304,Z5342,Z1304,Z1304⟩,⟨(R u103 Z2029 103),Z5745,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2846,(R Z6624 u104 104),Z2846,Z2846⟩⟩,⟨⟨Z557,Z4406,Z557,Z557⟩,⟨(R u12 Z1425 12),Z5438,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2321 109),Z5976,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u60 Z3067 60),Z6843,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z931,Z4598,Z931,Z931⟩,⟨(R u29 Z1566 29),Z5533,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2516 113),(R Z6144 u44 44),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3452,Z7089,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3761,Z7559,(R u65 Z69 65)⟩,⟨Z1148,Z5259,Z1148,Z1148⟩,⟨Z1859,Z5662,Z1859,Z1859⟩,⟨Z2749,Z6496,Z2749,Z2749⟩⟩,⟨⟨Z343,Z4266,Z343,Z343⟩,⟨Z1347,(R Z5366 u106 106),Z1347,Z1347⟩,⟨Z2156,Z5778,Z2156,Z2156⟩,⟨(R u113 Z2928 113),Z6680,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4462,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5458,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6010,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u128 Z3196 128),(R Z6894 u44 44),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z970,(R Z4660 u106 106),Z970,Z970⟩,⟨(R (R Z1629 u16 16) u64 64),Z5557,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),(R Z6202 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3500,(R Z7152 u44 44),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R Z7714 u44 44),(R u65 Z117 65)⟩,⟨(R Z1197 u88 88),(R Z5296 u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1924,Z5693,Z1924,Z1924⟩,⟨Z2778,(R Z6540 u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u1 Z408 1),Z4316,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1380,Z5388,Z1380,Z1380⟩,⟨Z2223,Z5807,Z2223,Z2223⟩,⟨Z2990,Z6753,Z2990,Z2990⟩⟩,⟨⟨(R u80 Z756 80),Z4506,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1492 93),(R Z5489 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6052,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u128 Z3300 128),Z6957,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z999,Z4708,Z999,Z999⟩,⟨Z1712,Z5586,Z1712,Z1712⟩,⟨(R u49 Z2586 49),Z6260,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3591,Z7246,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3652,(R (R Z7370 u44 44) u104 104),(R u65 Z24 65)⟩,⟨(R Z1037 u88 88),Z5210,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u103 Z1797 103),Z5615,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u60 Z2648 60),(R Z6376 u44 44),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3878,(R Z7771 u104 104),(R (R Z193 u72 72) u76 76)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z5328,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R Z1976 u104 104),Z5721,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u103 Z2823 103),Z6594,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z512,Z4368,Z512,Z512⟩,⟨Z1410,Z5422,Z1410,Z1410⟩,⟨(R u45 Z2302 45),Z5864,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3043,Z6815,Z3043,Z3043⟩⟩,⟨⟨Z905,Z4554,Z905,Z905⟩,⟨(R u93 Z1528 93),Z5517,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2491 49),Z6096,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3339,Z7039,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,(R Z7532 u44 44),(R u1 Z41 1)⟩,⟨(R u24 Z1108 24),Z5242,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1834,Z5643,Z1834,Z1834⟩,⟨(R u113 Z2708 113),(R Z6420 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z292,(R Z4227 u106 106),Z7835,Z292⟩,⟨Z1323,Z5347,Z1323,Z1323⟩,⟨(R u8 Z2045 8),(R Z5754 u106 106),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u24 Z2856 24),(R Z6640 u44 44),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R Z561 u76 76),Z4416,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5443,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2325 109),Z5988,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6856 u44 44) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z936,Z4608,Z936,Z936⟩,⟨(R u93 Z1580 93),Z5538,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2521 113),Z6154,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3458,Z7093,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3765,(R Z7597 u104 104),Z88⟩,⟨(R u24 Z1158 24),(R Z5270 u106 106),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1866 u104 104),Z5667,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2759,(R Z6508 u44 44),Z2759,Z2759⟩⟩,⟨⟨(R Z347 u72 72),Z4277,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1354,Z5371,Z1354,Z1354⟩,⟨(R Z2160 u44 44),Z5784,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2942,Z6696,Z2942,Z2942⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4468,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1473 29),Z5463,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2363 109),Z6018,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3232 u64 64),Z6906,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z983,(R Z4671 u106 106),Z983,Z983⟩,⟨(R u80 Z1644 80),(R Z5568 u106 106),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2553 113),Z6212,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3536,(R Z7180 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3825,Z7725,(R u65 Z127 65)⟩,⟨(R u24 Z1202 24),Z5302,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1940,Z5698,Z1940,Z1940⟩,⟨Z2782,Z6548,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z446 65),Z4326,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1384,(R Z5401 u106 106),Z1384,Z1384⟩,⟨Z2230,Z5813,Z2230,Z2230⟩,⟨(R (R Z2996 u106 106) u124 124),Z6759,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u80 Z813 80),Z4511,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1496 93),Z5494,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6064,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u128 Z3310 128),(R Z6984 u104 104),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨Z1004,Z4718,Z1004,Z1004⟩,⟨Z1737,Z5592,Z1737,Z1737⟩,⟨(R u49 Z2590 49),Z6272,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3614,(R Z7266 u104 104),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3661,Z7390,(R u65 Z28 65)⟩,⟨(R Z1041 u88 88),Z5216,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u103 Z1808 103),Z5621,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2664,Z6384,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z227 65),Z3882,Z7789,(R u65 Z227 65)⟩,⟨(R u29 Z1255 29),(R Z5333 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2021 103),(R Z5733 u106 106),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2830 103),(R Z6606 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z522 12),Z4379,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u12 Z1416 12),Z5427,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2313 109),Z5954,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3047 u124 124),(R Z6832 u44 44),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z920,Z4576,Z920,Z920⟩,⟨(R u93 Z1535 93),Z5522,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2508 113),Z6120,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3422,Z7057,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R Z7541 u104 104),(R u1 Z45 1)⟩,⟨Z1131,Z5248,Z1131,Z1131⟩,⟨(R Z1844 u44 44),Z5649,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2720 113),Z6428,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4238,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1330,Z5352,Z1330,Z1330⟩,⟨(R u8 Z2050 8),Z5759,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u128 Z2868 128),Z6656,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u12 Z567 12),Z4426,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1440,Z5448,Z1440,Z1440⟩,⟨(R u45 Z2330 45),Z5996,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6864 u44 44),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z957,(R Z4650 u106 106),Z957,Z957⟩,⟨(R u93 Z1590 93),Z5546,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2525 49),Z6172,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3465,Z7119,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,(R Z7689 u104 104),(R u1 Z92 1)⟩,⟨Z1186,(R Z5278 u106 106),Z1186,Z1186⟩,⟨Z1871,Z5674,Z1871,Z1871⟩,⟨Z2770,Z6518,Z2770,Z2770⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4294,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1358,Z5377,Z1358,Z1358⟩,⟨(R Z2210 u44 44),(R Z5797 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u60 Z2950 60),(R Z6723 u104 104),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4486 u106 106),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1484 93),Z5472,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2385 45),Z6030,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3237,Z6946,Z3237,Z3237⟩⟩,⟨⟨Z988,Z4686,Z988,Z988⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5573,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),Z6226,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3564,Z7216,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z141,Z3858,Z7735,Z141⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5312,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1948,Z5704,Z1948,Z1948⟩,⟨Z2786,Z6556,Z2786,Z2786⟩⟩,⟨⟨Z459,Z4334,Z459,Z459⟩,⟨Z1394,Z5406,Z1394,Z1394⟩,⟨Z2238,(R Z5842 u106 106),Z2238,Z2238⟩,⟨(R u60 Z3000 60),(R Z6772 u44 44),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4519,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨Z1500,Z5499,Z1500,Z1500⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6072 u104 104),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R u128 (R Z3315 u124 124) 128),(R Z6994 u44 44),(R u128 (R Z3315 u124 124) 128),(R u128 (R Z3315 u124 124) 128)⟩⟩,⟨⟨Z1009,Z4731,Z1009,Z1009⟩,⟨Z1757,Z5597,Z1757,Z1757⟩,⟨(R u113 Z2604 113),Z6286,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3619,(R Z7275 u44 44),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3639,(R Z7312 u104 104),(R u1 Z10 1)⟩,⟨Z1024,Z5198,Z1024,Z1024⟩,⟨(R Z1763 u106 106),Z5604,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2615 113),Z6360,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z177,Z3866,(R Z7746 u104 104),Z177⟩,⟨(R u24 (R u8 Z1213 8) 24),(R Z5320 u106 106),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z1969,Z5712,Z1969,Z1969⟩,⟨(R Z2810 u39 39),(R Z6576 u44 44),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u14 Z478 14),Z4350,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1402,Z5413,Z1402,Z1402⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5852 u106 106),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3012,Z6800,Z3012,Z3012⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4536,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1505 29),Z5508,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2468 80),Z6082,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3325,(R Z7014 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,Z7498,(R u65 Z34 65)⟩,⟨(R u93 Z1077 93),(R Z5228 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1821,(R Z5634 u106 106),Z1821,Z1821⟩,⟨(R Z2675 u124 124),Z6406,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z4190,(R (R Z7801 u44 44) u104 104),(R u14 (R u8 Z249 8) 14)⟩,⟨(R u93 Z1292 93),Z5339,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5741,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2840,(R Z6616 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z554,Z4399,Z554,Z554⟩,⟨(R u12 Z1421 12),Z5434,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2318 109),Z5966,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 Z3054 60),(R Z6840 u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z926,(R Z4594 u106 106),Z926,Z926⟩,⟨(R u29 Z1557 29),Z5530,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2513 113),Z6136,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3437,Z7086,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R Z7547 u44 44),(R u65 Z66 65)⟩,⟨(R Z1145 u88 88),Z5256,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1853,Z5657,Z1853,Z1853⟩,⟨Z2737,Z6440,Z2737,Z2737⟩⟩,⟨⟨Z340,Z4248,Z340,Z340⟩,⟨Z1342,Z5362,Z1342,Z1342⟩,⟨(R u109 Z2122 109),(R Z5773 u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),Z6668,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4451,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5454,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2335 45),(R Z6004 u44 44),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3182 u64 64),Z6887,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z967,(R Z4656 u106 106),Z967,Z967⟩,⟨(R u93 Z1595 93),Z5553,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2530 49),Z6192,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3495,(R Z7130 u44 44),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3810,(R Z7706 u104 104),(R u1 Z104 1)⟩,⟨Z1194,(R Z5292 u106 106),Z1194,Z1194⟩,⟨(R u109 Z1906 109),(R Z5689 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2775,Z6534,Z2775,Z2775⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4308,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1370,Z5384,Z1370,Z1370⟩,⟨Z2220,Z5803,Z2220,Z2220⟩,⟨(R u60 Z2962 60),Z6737,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4496,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1489 93),Z5479,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2409 109),Z6046,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u128 Z3294 128),(R Z6952 u44 44),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R u24 Z996 24),Z4702,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5580,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2577 49),Z6252,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3575,Z7243,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R Z7345 u104 104),(R u65 Z21 65)⟩,⟨Z1031,Z5206,Z1031,Z1031⟩,⟨Z1789,(R Z5610 u106 106),Z1789,Z1789⟩,⟨(R u60 Z2645 60),Z6368,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z190 u72 72),Z3875,Z7761,(R Z190 u72 72)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5325,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨(R Z1973 u104 104),(R Z5718 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2820,Z6584,Z2820,Z2820⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4362,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1407,Z5419,Z1407,Z1407⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z5858,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3038,(R Z6810 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4547,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1509 29),(R Z5514 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6090,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3333,(R Z7019 u44 44),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,(R Z7523 u104 104),(R u1 Z38 1)⟩,⟨Z1095,Z5237,Z1095,Z1095⟩,⟨Z1828,Z5639,Z1828,Z1828⟩,⟨(R Z2680 u124 124),Z6414,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u8 Z263 8),Z4215,(R Z7821 u44 44),(R u8 Z263 8)⟩,⟨Z1307,Z5343,Z1307,Z1307⟩,⟨Z2041,Z5748,Z2041,Z2041⟩,⟨(R u24 Z2847 24),(R Z6632 u44 44),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z558,Z4407,Z558,Z558⟩,⟨(R u60 Z1426 60),Z5439,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2322 109),Z5978,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z6848 u104 104),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z932,Z4599,Z932,Z932⟩,⟨(R u29 Z1567 29),(R Z5535 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2517 113),Z6146,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3454,Z7090,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,(R Z7580 u104 104),(R u65 Z70 65)⟩,⟨(R u24 Z1149 24),(R Z5261 u106 106),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1860,Z5663,Z1860,Z1860⟩,⟨Z2750,Z6500,Z2750,Z2750⟩⟩,⟨⟨(R u103 Z344 103),Z4270,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1348,Z5367,Z1348,Z1348⟩,⟨(R Z2157 u44 44),Z5779,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2933 113),Z6682,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4463,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1468 29),Z5459,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6012,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u128 Z3198 128),Z6899,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z971,(R Z4666 u106 106),Z971,Z971⟩,⟨(R u80 Z1638 80),Z5558,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2550 113),(R Z6204 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3501,(R Z7154 u44 44),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3818,(R Z7715 u44 44),(R u65 Z118 65)⟩,⟨(R Z1198 u88 88),(R Z5297 u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1931,Z5694,Z1931,Z1931⟩,⟨Z2779,(R Z6542 u44 44),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z434 65),Z4318,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1381,Z5389,Z1381,Z1381⟩,⟨Z2224,Z5809,Z2224,Z2224⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z6756 u104 104),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u80 Z757 80),Z4507,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1493 93),(R Z5490 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2420 109),Z6058,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u128 Z3304 128),(R Z6964 u44 44),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨(R u24 Z1000 24),Z4714,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1723,Z5587,Z1723,Z1723⟩,⟨(R u49 Z2587 49),(R Z6262 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3595,(R Z7249 u104 104),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3653,(R Z7372 u104 104),(R u65 Z25 65)⟩,⟨(R Z1038 u88 88),Z5212,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 Z1798 103),Z5616,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2651,Z6378,Z2651,Z2651⟩⟩,⟨⟨(R Z218 u13 13),Z3879,(R Z7776 u44 44),(R Z218 u13 13)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5329,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R u103 Z2015 103),Z5723,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2827 103),Z6596,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u12 Z515 12),Z4370,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1411,(R Z5424 u106 106),Z1411,Z1411⟩,⟨(R u45 Z2303 45),Z5865,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3044,Z6829,Z3044,Z3044⟩⟩,⟨⟨Z906,(R Z4563 u106 106),Z906,Z906⟩,⟨(R u93 Z1530 93),Z5519,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2505 49),Z6108,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3341,Z7042,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,Z7533,(R u1 Z42 1)⟩,⟨(R u24 Z1111 24),Z5243,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1837,Z5645,Z1837,Z1837⟩,⟨(R u113 Z2713 113),(R Z6422 u44 44),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4228 u106 106),Z7844,(R (R Z294 u72 72) u78 78)⟩,⟨Z1327,Z5348,Z1327,Z1327⟩,⟨(R u8 Z2046 8),Z5755,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u24 Z2859 24),(R Z6644 u44 44),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R Z562 u76 76),Z4418,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u60 Z1431 60),Z5444,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2326 109),Z5990,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6857 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z941,Z4615,Z941,Z941⟩,⟨(R u93 Z1581 93),Z5540,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2522,Z6156,Z2522,Z2522⟩,⟨Z3460,Z7096,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3767,(R (R Z7605 u44 44) u104 104),(R u1 Z89 1)⟩,⟨Z1161,Z5272,Z1161,Z1161⟩,⟨(R Z1867 u104 104),Z5668,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2763,Z6510,Z2763,Z2763⟩⟩,⟨⟨(R u8 Z354 8),Z4280,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1355,Z5372,Z1355,Z1355⟩,⟨(R Z2162 u44 44),Z5785,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2946,Z6704,Z2946,Z2946⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4470,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1476 29),Z5464,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2381 u78 78) u106 106),Z6020,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨(R Z3233 u64 64),(R Z6909 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z984,(R Z4672 u106 106),Z984,Z984⟩,⟨(R u128 Z1645 128),(R Z5570 u106 106),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u113 Z2554 113),Z6216,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3546,(R Z7181 u44 44),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,Z7728,(R u65 Z128 65)⟩,⟨(R u24 Z1203 24),Z5303,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1943,Z5700,Z1943,Z1943⟩,⟨Z2783,Z6550,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z447 65),Z4327,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1385,(R Z5402 u106 106),Z1385,Z1385⟩,⟨Z2235,Z5816,Z2235,Z2235⟩,⟨(R Z2997 u106 106),Z6766,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),Z4512,(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1497 93),Z5495,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2424 109),Z6066,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u128 (R Z3311 u124 124) 128),(R Z6985 u44 44),(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨(R u24 Z1006 24),Z4719,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1750,Z5593,Z1750,Z1750⟩,⟨(R u49 Z2591 49),Z6276,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3615,(R Z7267 u104 104),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3668,Z7490,(R u65 Z29 65)⟩,⟨Z1042,Z5217,Z1042,Z1042⟩,⟨(R u103 Z1809 103),Z5623,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2666,Z6386,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z232 65),Z3883,(R (R Z7797 u44 44) u104 104),(R u65 Z232 65)⟩,⟨(R u29 Z1260 29),Z5334,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2022 103),(R Z5734 u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2831,(R Z6608 u104 104),Z2831,Z2831⟩⟩,⟨⟨Z531,Z4380,Z531,Z531⟩,⟨(R u60 Z1417 60),Z5429,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2314 109),Z5956,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3048 u124 124),Z6833,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z921,Z4583,Z921,Z921⟩,⟨Z1553,Z5523,Z1553,Z1553⟩,⟨(R u113 Z2509 113),Z6128,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3427,(R Z7061 u44 44),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R Z7542 u104 104),(R u65 Z62 65)⟩,⟨Z1140,Z5249,Z1140,Z1140⟩,⟨Z1846,Z5652,Z1846,Z1846⟩,⟨(R u113 Z2726 113),Z6430,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4239,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1333,Z5354,Z1333,Z1333⟩,⟨Z2083,Z5760,Z2083,Z2083⟩,⟨(R u128 Z2871 128),Z6658,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4442 u106 106),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1441,Z5449,Z1441,Z1441⟩,⟨(R u45 Z2331 45),(R Z5998 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6865 u44 44),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z958,(R Z4651 u106 106),Z958,Z958⟩,⟨(R u93 Z1591 93),Z5547,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2526 49),Z6180,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3467,(R Z7120 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3793,(R Z7690 u44 44),(R u1 Z100 1)⟩,⟨Z1187,Z5279,Z1187,Z1187⟩,⟨(R u45 Z1879 45),Z5675,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2771,Z6520,Z2771,Z2771⟩⟩,⟨⟨(R u8 Z360 8),Z4296,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1359,Z5378,Z1359,Z1359⟩,⟨(R Z2211 u44 44),(R Z5798 u106 106),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2952,(R Z6724 u44 44),Z2952,Z2952⟩⟩,⟨⟨Z724,(R Z4487 u106 106),Z724,Z724⟩,⟨(R u93 Z1485 93),(R Z5474 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2386 45),Z6034,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u128 Z3242 128),Z6948,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z989,Z4687,Z989,Z989⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5575,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),Z6228,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3566,Z7239,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3859,(R (R Z7741 u44 44) u104 104),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u24 Z1208 24),Z5313,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z1956,Z5707,Z1956,Z1956⟩,⟨Z2787,Z6560,Z2787,Z2787⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4336,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1395,Z5407,Z1395,Z1395⟩,⟨Z2239,(R Z5843 u106 106),Z2239,Z2239⟩,⟨(R u60 Z3004 60),Z6774,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4520,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1501 29),Z5501,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z6074 u44 44),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R u128 (R Z3316 u124 124) 128),(R (R Z7009 u44 44) u104 104),(R u128 (R Z3316 u124 124) 128),(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨Z1017,Z4732,Z1017,Z1017⟩,⟨(R Z1759 u106 106),Z5598,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2605 113),Z6288,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3620,(R Z7276 u44 44),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3641,Z7318,(R u1 Z18 1)⟩,⟨Z1025,(R Z5201 u106 106),Z1025,Z1025⟩,⟨Z1765,Z5606,Z1765,Z1765⟩,⟨(R u113 Z2616 113),Z6362,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z183,Z3868,(R Z7748 u44 44),Z183⟩,⟨(R u24 Z1214 24),Z5321,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z1970,Z5713,Z1970,Z1970⟩,⟨(R u103 Z2816 103),Z6578,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4352,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1403,Z5414,Z1403,Z1403⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z5853,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3015,Z6803,Z3015,Z3015⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4538,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5510,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6084,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3327,(R Z7016 u44 44),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3697,(R Z7514 u104 104),Z35⟩,⟨(R u93 Z1082 93),Z5230,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1822,(R Z5636 u106 106),Z1822,Z1822⟩,⟨(R Z2676 u124 124),Z6408,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u14 (R u8 Z258 8) 14),Z4194,(R Z7810 u104 104),(R u14 (R u8 Z258 8) 14)⟩,⟨(R u93 Z1293 93),Z5340,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5742,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2843,(R Z6620 u104 104),Z2843,Z2843⟩⟩,⟨⟨Z555,Z4402,Z555,Z555⟩,⟨(R u60 Z1422 60),(R Z5436 u106 106),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2319 109),Z5968,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3056 60),(R Z6841 u44 44),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z927,(R Z4595 u106 106),Z927,Z927⟩,⟨(R u29 Z1564 29),Z5531,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),(R Z6138 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3439,(R Z7087 u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R Z7548 u44 44),(R u65 Z67 65)⟩,⟨Z1146,Z5257,Z1146,Z1146⟩,⟨Z1854,Z5659,Z1854,Z1854⟩,⟨Z2742,Z6444,Z2742,Z2742⟩⟩,⟨⟨(R u103 Z341 103),Z4254,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1343,Z5363,Z1343,Z1343⟩,⟨(R u109 Z2128 109),Z5774,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2921 113),Z6674,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4452,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5455,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6006,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3183,Z6890,Z3183,Z3183⟩⟩,⟨⟨Z968,(R Z4658 u106 106),Z968,Z968⟩,⟨Z1606,Z5554,Z1606,Z1606⟩,⟨(R u49 Z2531 49),Z6194,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3496,(R (R Z7145 u44 44) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,(R Z7710 u104 104),(R u65 Z115 65)⟩,⟨(R Z1195 u88 88),(R Z5293 u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5691 u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2776,Z6536,Z2776,Z2776⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4310,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1374,Z5385,Z1374,Z1374⟩,⟨Z2221,Z5805,Z2221,Z2221⟩,⟨Z2965,(R Z6740 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R Z750 u13 13),Z4498,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1490 93),Z5480,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6048,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u128 Z3298 128),Z6953,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨Z997,Z4704,Z997,Z997⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5582,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2578 49),Z6254,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3578,Z7244,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R Z7346 u44 44),(R u65 Z22 65)⟩,⟨Z1035,Z5207,Z1035,Z1035⟩,⟨(R Z1791 u39 39),Z5612,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u60 Z2646 60),(R Z6370 u104 104),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R Z191 u76 76),Z3876,(R (R Z7769 u44 44) u104 104),(R Z191 u76 76)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5326,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R Z1974 u104 104),Z5719,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u103 Z2821 103),Z6588,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4364,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1408,Z5420,Z1408,Z1408⟩,⟨(R u45 Z2297 45),Z5859,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3041,(R Z6811 u44 44),Z3041,Z3041⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4551,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5515,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6092,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3335,(R Z7020 u44 44),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,(R Z7524 u44 44),(R u1 Z39 1)⟩,⟨(R u24 Z1096 24),Z5238,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1830,Z5641,Z1830,Z1830⟩,⟨Z2681,Z6416,Z2681,Z2681⟩⟩,⟨⟨(R u14 Z267 14),Z4220,(R Z7825 u44 44),(R u14 Z267 14)⟩,⟨Z1321,(R Z5345 u106 106),Z1321,Z1321⟩,⟨(R u8 Z2043 8),Z5749,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2852,(R Z6636 u44 44),Z2852,Z2852⟩⟩,⟨⟨(R Z559 u76 76),Z4408,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u12 Z1427 12),Z5441,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2323 109),Z5980,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z6849 u44 44),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z933,Z4602,Z933,Z933⟩,⟨(R u29 Z1568 29),Z5536,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2518 113),Z6148,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3455,Z7091,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,Z7582,(R u65 Z71 65)⟩,⟨(R u24 Z1154 24),Z5264,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1864,(R Z5665 u106 106),Z1864,Z1864⟩,⟨Z2754,(R Z6502 u104 104),Z2754,Z2754⟩⟩,⟨⟨(R u103 Z345 103),Z4273,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1349,Z5368,Z1349,Z1349⟩,⟨(R Z2158 u44 44),Z5781,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2934 113),Z6684,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4466,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1469 29),Z5460,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2357 109),Z6014,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3209,Z6903,Z3209,Z3209⟩⟩,⟨⟨Z979,(R Z4667 u106 106),Z979,Z979⟩,⟨(R u128 Z1639 128),(R Z5566 u106 106),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u113 Z2551 113),(R Z6208 u44 44),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3505,(R Z7156 u44 44),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3821,(R Z7716 u44 44),(R u65 Z125 65)⟩,⟨(R Z1199 u88 88),Z5299,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1936,Z5696,Z1936,Z1936⟩,⟨Z2780,(R Z6544 u44 44),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z440 65),Z4319,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1382,(R Z5398 u106 106),Z1382,Z1382⟩,⟨Z2225,Z5810,Z2225,Z2225⟩,⟨(R Z2994 u124 124),(R Z6757 u44 44),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 Z758 80),Z4508,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1494 93),(R Z5492 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2421 109),Z6060,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u128 Z3305 128),Z6982,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨(R u24 Z1001 24),Z4715,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1735,Z5588,Z1735,Z1735⟩,⟨(R u49 Z2588 49),(R Z6268 u44 44),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3596,(R Z7250 u44 44),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3654,(R Z7381 u44 44),(R u65 Z26 65)⟩,⟨Z1039,Z5213,Z1039,Z1039⟩,⟨Z1799,Z5619,Z1799,Z1799⟩,⟨Z2660,Z6380,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z221 65),Z3880,(R Z7777 u44 44),(R u65 Z221 65)⟩,⟨(R u24 Z1223 24),Z5330,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R u103 Z2016 103),Z5724,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2828,(R (R Z6602 u44 44) u104 104),Z2828,Z2828⟩⟩,⟨⟨(R u12 Z518 12),Z4374,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1412,Z5425,Z1412,Z1412⟩,⟨(R u45 Z2306 45),Z5868,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3045,Z6830,Z3045,Z3045⟩⟩,⟨⟨Z907,Z4568,Z907,Z907⟩,⟨(R u93 Z1531 93),Z5520,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),Z6114,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3368,(R Z7046 u44 44),Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,(R (R Z7539 u44 44) u104 104),(R u1 Z43 1)⟩,⟨Z1114,Z5245,Z1114,Z1114⟩,⟨(R Z1840 u44 44),Z5646,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2714 113),(R Z6424 u44 44),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4234,Z7846,(R (R Z295 u72 72) u78 78)⟩,⟨Z1328,Z5350,Z1328,Z1328⟩,⟨(R u8 Z2048 8),Z5756,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2861 u64 64),(R Z6648 u44 44),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z563 u76 76),Z4420,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5445,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2328 109),Z5992,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6858 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z953,Z4616,Z953,Z953⟩,⟨(R u93 Z1582 93),Z5541,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2523 49),Z6160,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3462,(R Z7100 u44 44),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3769,(R Z7614 u44 44),(R u1 Z90 1)⟩,⟨Z1167,Z5273,Z1167,Z1167⟩,⟨(R Z1869 u104 104),Z5670,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2764,Z6512,Z2764,Z2764⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R Z4287 u106 106),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1356,Z5373,Z1356,Z1356⟩,⟨Z2189,Z5788,Z2189,Z2189⟩,⟨(R u60 Z2947 60),Z6713,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4471,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1477 29),Z5469,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2382,Z6022,Z2382,Z2382⟩,⟨(R Z3234 u64 64),(R Z6910 u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z985,Z4678,Z985,Z985⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5571 u106 106),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u113 Z2555 113),Z6218,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3547,Z7183,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R Z7733 u104 104),(R u65 Z129 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5305,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1945,Z5701,Z1945,Z1945⟩,⟨Z2784,Z6552,Z2784,Z2784⟩⟩,⟨⟨(R u65 Z452 65),Z4331,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1388,Z5403,Z1388,Z1388⟩,⟨Z2236,(R Z5838 u106 106),Z2236,Z2236⟩,⟨(R (R Z2998 u106 106) u124 124),Z6770,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),Z4515,(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1498 93),Z5497,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2435,Z6068,Z2435,Z2435⟩,⟨(R u128 (R Z3312 u124 124) 128),Z6986,(R u128 (R Z3312 u124 124) 128),(R u128 (R Z3312 u124 124) 128)⟩⟩,⟨⟨(R u24 Z1007 24),Z4720,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1751,Z5594,Z1751,Z1751⟩,⟨(R u113 Z2602 113),Z6280,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3616,(R Z7269 u104 104),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3672,(R Z7493 u104 104),(R u65 Z30 65)⟩,⟨(R u29 Z1044 29),Z5220,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1815,Z5624,Z1815,Z1815⟩,⟨Z2667,Z6388,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z233 65),Z3885,(R (R Z7798 u44 44) u104 104),(R u65 Z233 65)⟩,⟨(R u93 Z1281 93),Z5335,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2023 103),(R Z5736 u106 106),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2832 103),(R Z6610 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z538,Z4384,Z538,Z538⟩,⟨Z1418,Z5430,Z1418,Z1418⟩,⟨(R u109 Z2315 109),Z5958,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3049 u124 124),Z6834,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z922,Z4584,Z922,Z922⟩,⟨(R u29 Z1554 29),(R Z5525 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2510 113),Z6130,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3432,Z7082,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3737,(R Z7543 u104 104),(R u65 Z63 65)⟩,⟨(R Z1142 u88 88),(R Z5251 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1847,Z5653,Z1847,Z1847⟩,⟨Z2731,Z6432,Z2731,Z2731⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4240,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1335,(R Z5356 u106 106),Z1335,Z1335⟩,⟨(R u45 Z2084 45),(R Z5769 u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u128 Z2877 128),Z6660,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4443 u106 106),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1444,Z5450,Z1444,Z1444⟩,⟨(R u45 Z2332 45),(R Z6000 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3158,(R Z6867 u44 44),Z3158,Z3158⟩⟩,⟨⟨Z959,(R Z4652 u106 106),Z959,Z959⟩,⟨(R u93 Z1592 93),Z5549,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2527 49),Z6182,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3488,(R Z7121 u44 44),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3794,(R Z7698 u44 44),(R u1 Z101 1)⟩,⟨Z1190,Z5281,Z1190,Z1190⟩,⟨(R Z1894 u39 39),Z5676,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2772,Z6524,Z2772,Z2772⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4298,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1360,Z5380,Z1360,Z1360⟩,⟨(R Z2212 u44 44),(R Z5800 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u60 Z2958 60),Z6725,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4490,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1486 93),Z5475,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2394 45),Z6035,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3263,Z6949,Z3263,Z3263⟩⟩,⟨⟨(R u24 Z990 24),Z4691,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5576,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2574,Z6238,Z2574,Z2574⟩,⟨Z3570,(R Z7240 u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3860,(R Z7742 u104 104),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5316,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1957,Z5708,Z1957,Z1957⟩,⟨Z2796,Z6564,Z2796,Z2796⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R Z4342 u106 106),(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨Z1396,Z5408,Z1396,Z1396⟩,⟨Z2240,(R Z5845 u106 106),Z2240,Z2240⟩,⟨(R u60 Z3005 60),Z6795,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R Z4526 u106 106),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1502 29),Z5502,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6076 u44 44),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3318,(R Z7010 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z1018,Z5195,Z1018,Z1018⟩,⟨(R Z1760 u106 106),Z5599,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2612 113),Z6350,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3632,Z7278,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3642,Z7323,(R u65 Z19 65)⟩,⟨Z1029,Z5203,Z1029,Z1029⟩,⟨(R Z1786 u39 39),Z5607,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2617 113),Z6364,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3873,(R Z7749 u44 44),(R (R Z188 u72 72) u76 76)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5322,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R Z1971 u104 104),Z5715,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2817,Z6580,Z2817,Z2817⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4353,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1404,Z5417,Z1404,Z1404⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z5855,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3018,Z6807,Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4539,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1507 29),Z5511,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u128 Z2473 128),Z6086,(R u128 Z2473 128),(R u128 Z2473 128)⟩,⟨Z3328,(R Z7017 u44 44),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3707,Z7516,(R u1 Z36 1)⟩,⟨(R u93 Z1083 93),Z5235,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1824,(R Z5637 u106 106),Z1824,Z1824⟩,⟨(R Z2678 u124 124),Z6410,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z4198,(R Z7818 u44 44),(R u14 (R u8 Z261 8) 14)⟩,⟨(R u93 Z1299 93),Z5341,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u103 Z2028 103) u104 104),Z5743,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u24 Z2844 24),(R Z6622 u104 104),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z556,Z4404,Z556,Z556⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5437,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2320 109),Z5974,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 Z3061 60),Z6842,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z930,(R Z4596 u106 106),Z930,Z930⟩,⟨(R u29 Z1565 29),Z5532,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),(R Z6140 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3451,(R Z7088 u44 44),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R Z7550 u44 44),(R u65 Z68 65)⟩,⟨(R Z1147 u88 88),Z5258,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1858,Z5661,Z1858,Z1858⟩,⟨Z2748,Z6494,Z2748,Z2748⟩⟩,⟨⟨(R u103 Z342 103),Z4258,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1345,Z5364,Z1345,Z1345⟩,⟨(R Z2133 u106 106),Z5775,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2927 113),Z6676,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4454,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z5457 u106 106),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2337 45),Z6008,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 Z3195 128),(R Z6893 u104 104),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z969,(R Z4659 u106 106),Z969,Z969⟩,⟨(R u24 Z1617 24),Z5555,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2532 49),Z6196,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3498,(R Z7146 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,(R Z7712 u44 44),(R u65 Z116 65)⟩,⟨(R Z1196 u88 88),(R Z5294 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5692 u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2777,(R Z6538 u104 104),Z2777,Z2777⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4314,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1377,Z5386,Z1377,Z1377⟩,⟨Z2222,Z5806,Z2222,Z2222⟩,⟨Z2979,(R Z6741 u44 44),Z2979,Z2979⟩⟩,⟨⟨(R u80 Z755 80),Z4499,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1491 93),(R Z5488 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2412 109),Z6050,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u128 Z3299 128),Z6955,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨Z998,Z4706,Z998,Z998⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5583,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2579 49),Z6256,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3589,Z7245,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,Z7348,(R u65 Z23 65)⟩,⟨(R Z1036 u88 88),Z5208,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u103 Z1796 103),Z5613,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2647,(R Z6372 u104 104),Z2647,Z2647⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3877,(R Z7770 u104 104),(R (R Z192 u72 72) u76 76)⟩,⟨(R u24 Z1219 24),Z5327,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z1975,Z5720,Z1975,Z1975⟩,⟨Z2822,Z6592,Z2822,Z2822⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4366,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1409,Z5421,Z1409,Z1409⟩,⟨(R u45 Z2298 45),Z5862,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3042,Z6812,Z3042,Z3042⟩⟩,⟨⟨Z883,Z4552,Z883,Z883⟩,⟨(R u93 Z1527 93),Z5516,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2490 49),Z6094,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3337,Z7029,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R Z7531 u104 104),(R u1 Z40 1)⟩,⟨(R u24 Z1107 24),(R Z5240 u106 106),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1831,Z5642,Z1831,Z1831⟩,⟨(R u49 Z2682 49),(R Z6418 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z283,(R Z4226 u106 106),(R Z7830 u44 44),Z283⟩,⟨Z1322,Z5346,Z1322,Z1322⟩,⟨Z2044,Z5752,Z2044,Z2044⟩,⟨(R u24 Z2853 24),(R Z6638 u44 44),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z560 u76 76),Z4414,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u60 Z1428 60),Z5442,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2324 109),Z5986,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z6850,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z934,Z4604,Z934,Z934⟩,⟨(R u29 Z1569 29),Z5537,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2519 113),Z6150,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3456,Z7092,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z87,Z3764,Z7586,Z87⟩,⟨(R u24 Z1155 24),Z5266,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1865 u104 104),Z5666,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2757,(R Z6504 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u103 Z346 103),Z4276,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1353,Z5369,Z1353,Z1353⟩,⟨(R Z2159 u44 44),Z5782,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2939 113),Z6692,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4467,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1472 29),Z5462,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2358 109),Z6016,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3211,Z6904,Z3211,Z3211⟩⟩,⟨⟨Z980,(R Z4670 u106 106),Z980,Z980⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5567 u106 106),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u113 Z2552 113),Z6210,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3506,Z7165,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,Z7721,(R u65 Z126 65)⟩,⟨Z1200,Z5301,Z1200,Z1200⟩,⟨Z1937,Z5697,Z1937,Z1937⟩,⟨Z2781,Z6546,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z441 65),Z4322,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1383,(R Z5399 u106 106),Z1383,Z1383⟩,⟨Z2229,Z5812,Z2229,Z2229⟩,⟨(R (R Z2995 u106 106) u124 124),Z6758,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z776,Z4510,Z776,Z776⟩,⟨(R u93 Z1495 93),(R Z5493 u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6062,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u128 Z3306 128),Z6983,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R u24 Z1002 24),Z4716,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1736,Z5589,Z1736,Z1736⟩,⟨(R u49 Z2589 49),Z6270,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3613,(R (R Z7265 u44 44) u104 104),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3656,Z7383,(R u65 Z27 65)⟩,⟨(R Z1040 u88 88),(R Z5215 u106 106),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1800,Z5620,Z1800,Z1800⟩,⟨Z2661,Z6382,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z226 65),Z3881,(R Z7779 u44 44),(R u65 Z226 65)⟩,⟨Z1254,Z5331,Z1254,Z1254⟩,⟨(R u103 Z2019 103),(R Z5732 u106 106),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2829 103),(R (R Z6604 u44 44) u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u12 Z519 12),Z4378,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1413,Z5426,Z1413,Z1413⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5871,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R Z3046 u124 124),(R Z6831 u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z908,Z4575,Z908,Z908⟩,⟨(R u93 Z1533 93),Z5521,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2507 113),Z6118,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3395,Z7054,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3724,(R Z7540 u104 104),(R u1 Z44 1)⟩,⟨Z1127,Z5246,Z1127,Z1127⟩,⟨(R Z1843 u44 44),Z5648,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2719 113),Z6426,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4236,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1329,Z5351,Z1329,Z1329⟩,⟨(R u8 Z2049 8),Z5757,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2867,Z6654,Z2867,Z2867⟩⟩,⟨⟨Z564,Z4422,Z564,Z564⟩,⟨(R u60 (R u12 Z1433 12) 60),(R Z5447 u106 106),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨Z2329,Z5994,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6863 u44 44),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z954,Z4620,Z954,Z954⟩,⟨(R u93 Z1583 93),Z5542,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2524 49),Z6164,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3463,Z7118,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,Z7625,(R u1 Z91 1)⟩,⟨Z1174,Z5275,Z1174,Z1174⟩,⟨(R Z1870 u104 104),Z5671,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2769,Z6516,Z2769,Z2769⟩⟩,⟨⟨(R u8 Z357 8),(R Z4288 u106 106),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1357,(R Z5375 u106 106),Z1357,Z1357⟩,⟨Z2209,(R Z5796 u106 106),Z2209,Z2209⟩,⟨(R u60 Z2949 60),Z6720,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4476,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5471,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2383 45),Z6024,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3235 u64 64),(R Z6925 u44 44),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z986,Z4679,Z986,Z986⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5572,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u113 Z2556 113),Z6224,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3563,(R Z7207 u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R Z7734 u44 44),(R u65 Z130 65)⟩,⟨(R u24 Z1205 24),Z5308,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1946,Z5703,Z1946,Z1946⟩,⟨Z2785,Z6554,Z2785,Z2785⟩⟩,⟨⟨Z455,Z4333,Z455,Z455⟩,⟨Z1389,Z5404,Z1389,Z1389⟩,⟨Z2237,(R Z5839 u106 106),Z2237,Z2237⟩,⟨Z2999,(R Z6771 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4516,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u93 Z1499 93),Z5498,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6070 u104 104),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R u128 (R Z3313 u124 124) 128),Z6990,(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨(R u24 Z1008 24),Z4730,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1754,Z5596,Z1754,Z1754⟩,⟨(R u113 Z2603 113),Z6284,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3618,(R Z7274 u44 44),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3674,(R Z7494 u44 44),(R u65 Z31 65)⟩,⟨(R u93 Z1070 93),Z5223,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1818,(R Z5632 u106 106),Z1818,Z1818⟩,⟨Z2670,Z6392,Z2670,Z2670⟩⟩,⟨⟨Z244,Z3886,(R (R Z7799 u44 44) u104 104),Z244⟩,⟨(R u93 Z1286 93),Z5336,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5737 u106 106),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2833 103),(R Z6612 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z550,Z4388,Z550,Z550⟩,⟨(R u12 Z1419 12),Z5432,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2316 109),Z5962,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3050 u124 124),Z6837,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z923,Z4587,Z923,Z923⟩,⟨(R u29 Z1555 29),Z5526,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),Z6132,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3433,Z7084,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3741,(R Z7544 u104 104),(R u65 Z64 65)⟩,⟨(R Z1143 u88 88),Z5252,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1848,Z5654,Z1848,Z1848⟩,⟨Z2734,Z6434,Z2734,Z2734⟩⟩,⟨⟨Z300,Z4246,Z300,Z300⟩,⟨Z1337,Z5358,Z1337,Z1337⟩,⟨Z2107,(R Z5770 u106 106),Z2107,Z2107⟩,⟨(R (R Z2889 u88 88) u104 104),Z6664,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z579 12),Z4446,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1450,Z5452,Z1450,Z1450⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6002 u44 44),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3179 u64 64),Z6869,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z960,(R Z4654 u106 106),Z960,Z960⟩,⟨(R u93 Z1593 93),Z5550,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2528 49),Z6184,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3489,Z7122,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3795,Z7703,(R u1 Z102 1)⟩,⟨Z1191,Z5283,Z1191,Z1191⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5678,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2773,Z6526,Z2773,Z2773⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4300,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1368,Z5381,Z1368,Z1368⟩,⟨Z2217,(R Z5801 u106 106),Z2217,Z2217⟩,⟨(R u60 Z2959 60),Z6729,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4492,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1487 93),Z5476,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2395 45),Z6036,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 Z3292 128),Z6950,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R u24 Z994 24),Z4694,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5577,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2575,Z6242,Z2575,Z2575⟩,⟨Z3572,(R Z7241 u44 44),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3861,(R Z7743 u104 104),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z5317,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z1967,(R Z5710 u106 106),Z1967,Z1967⟩,⟨Z2802,(R Z6570 u104 104),Z2802,Z2802⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R Z4343 u106 106),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨Z1400,Z5410,Z1400,Z1400⟩,⟨Z2241,(R Z5848 u106 106),Z2241,Z2241⟩,⟨(R u60 Z3006 60),(R Z6798 u104 104),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4527 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5504,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6078,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3319,(R Z7011 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z1019,Z5196,Z1019,Z1019⟩,⟨Z1761,(R Z5601 u106 106),Z1761,Z1761⟩,⟨(R u113 Z2613 113),Z6352,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3633,Z7280,Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36154 ok36154)
