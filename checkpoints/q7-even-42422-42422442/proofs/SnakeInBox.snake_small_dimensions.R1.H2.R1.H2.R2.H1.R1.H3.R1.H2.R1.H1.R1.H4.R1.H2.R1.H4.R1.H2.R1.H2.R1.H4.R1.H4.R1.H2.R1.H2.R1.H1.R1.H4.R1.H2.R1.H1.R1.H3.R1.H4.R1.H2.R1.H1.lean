import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s26150 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375485) (lf 57349) (lf 57349)) (node (lf 1400875) (lf 1135012667535654928) (lf 1400875) (lf 1400875)) (node (lf 57730333745221) (lf 936826796073680910) (lf 57730333745221) (lf 57730333745221)) (node (lf 139654017663206) (lf 891802892078989348) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 9597722763) (lf 900809545872900120) (lf 9597722763) (lf 9597722763)) (node (lf 3288702993) (lf 9298059816646293913624) (lf 3288702993) (lf 3288702993)) (node (lf 5839167571) (lf 1062958374113345606) (lf 5839167571) (lf 5839167571)) (node (lf 17249001657) (lf 9076861030542101807152) (lf 17249001657) (lf 17249001657))) (node (node (lf 99516071190675) (lf 1144009973803499566) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416639157) (lf 7896071249239915102252) (lf 12416639157) (lf 12416639157)) (node (lf 2056413) (lf 7674638246268285353998) (lf 2056413) (lf 2056413)) (node (lf 3514795) (lf 1153055658313941062) (lf 3514795) (lf 3514795))) (node (node (lf 157234323701774) (lf 819738698689216528) (lf 157234323701774) (lf 157234323701774)) (node (lf 8523341871) (lf 1135007169977614390) (lf 8523341871) (lf 8523341871)) (node (lf 7315726437) (lf 8707655918795945803798) (lf 7315726437) (lf 7315726437)) (lf 3195205))) (node (node (node (lf 1335435) (lf 89620398407696) (lf 1335435) (lf 1335435)) (node (lf 59926403915789) (lf 1144030862041055248) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772246155) (lf 792716006044074006) (lf 15772246155) (lf 15772246155)) (node (lf 1657385143260479568) (lf 1107975676206186532) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 94567463469188) (lf 878297595318222876) (lf 94567463469188) (lf 94567463469188)) (node (lf 31339638579237) (lf 7084324429206577840156) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632852) (lf 639588118806249484) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056427) (lf 8707800052675719594040) (lf 2056427) (lf 2056427))) (node (node (lf 3691192343) (lf 900827140743299136) (lf 3691192343) (lf 3691192343)) (node (lf 1515673) (lf 7084360467899201519662) (lf 1515673) (lf 1515673)) (node (lf 6241820749) (lf 9002947934765865107470) (lf 6241820749) (lf 6241820749)) (node (lf 3440927) (lf 140753326932056) (lf 3440927) (lf 3440927))) (node (node (lf 6509764625) (lf 954848888546885648) (lf 6509764625) (lf 6509764625)) (node (lf 141300197695665) (lf 7896161332227578953792) (lf 141300197695665) (lf 141300197695665)) (node (lf 16443547813) (lf 1153030366324899862) (lf 16443547813) (lf 16443547813)) (lf 3457359))) (node (node (node (lf 10000375941) (lf 107215269134352) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486540) (lf 9297861658262689251352) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436399631) (lf 1044926383417786406) (lf 5436399631) (lf 5436399631)) (node (lf 16980549875) (lf 8707800042780114944038) (lf 16980549875) (lf 16980549875))) (node (node (lf 95667109314694) (lf 1134992876326379548) (lf 95667109314694) (lf 95667109314694)) (node (lf 9002857885867424759956) (lf 7379508363183486566428) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426781003847) (lf 936825694213242892) (lf 65426781003847) (lf 65426781003847)) (node (lf 1720444884832075838) (lf 936856480538820676) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 963870386017198226) (lf 1144019869408149568) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1466523) (lf 1008901980485681198) (lf 1466523) (lf 1466523)) (node (lf 6510288977) (lf 7305649324896429572116) (lf 6510288977) (lf 6510288977)) (lf 3375405)) (node (node (lf 10773348927598900822020) (lf 810743593928343568) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 46734412161093) (lf 1008923970718318668) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911015) (lf 6789149506826970382372) (lf 16040911015) (lf 16040911015)) (lf 3440987))) (node (node (node (lf 10134610055) (lf 138551552344080) (lf 10134610055) (lf 10134610055)) (node (lf 131403519221903) (lf 7379517368183718068248) (lf 131403519221903) (lf 131403519221903)) (node (lf 794705) (lf 936849887965347896) (lf 794705) (lf 794705)) (node (lf 65427854778423) (lf 7674737344151785357360) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 12013707411) (lf 1008900880973979692) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 1008892084881031196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348809) (lf 1153003977508569102) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249050849) (lf 1153051260133146692) (lf 17249050849) (lf 17249050849))) (node (node (lf 101715094462613) (lf 1135023662652096579) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980123837) (lf 7896071253637961613364) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 1071938082557329428) (lf 1892581) (lf 1892581)) (lf 3178809)) (node (node (lf 127005875298439) (lf 1008905279020367888) (lf 127005875298439) (lf 127005875298439)) (node (lf 98531217821732469624815622) (lf 792718755963994124) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104127639725) (lf 7674674287159932289060) (lf 139104127639725) (lf 139104127639725)) (lf 3309929)))) (node (node (node (node (lf 548883) (lf 3473789) (lf 548883) (lf 548883)) (node (lf 11745468587) (lf 963880277192015888) (lf 11745468587) (lf 11745468587)) (node (lf 13490512069) (lf 1071934784895041550) (lf 13490512069) (lf 13490512069)) (node (lf 139654017630382) (lf 9002902910864219226148) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1155085) (lf 954846689523949592) (lf 1155085) (lf 1155085)) (node (lf 12953460911) (lf 1008889885857775640) (lf 12953460911) (lf 12953460911)) (node (lf 14430134419) (lf 127553751547992) (lf 14430134419) (lf 14430134419)) (node (lf 17248886969) (lf 7305793459875714990136) (lf 17248886969) (lf 17248886969))) (node (node (lf 117108525703317) (lf 1008905279020490804) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416639129) (lf 900814488574951468) (lf 12416639129) (lf 12416639129)) (node (lf 2056415) (lf 8707691943194918322190) (lf 2056415) (lf 2056415)) (node (lf 3457297) (lf 1098992666073038928) (lf 3457297) (lf 3457297))) (node (node (lf 794653) (lf 954846689523597328) (lf 794653) (lf 794653)) (node (lf 17114341567) (lf 9371954895824997842998) (lf 17114341567) (lf 17114341567)) (node (lf 7315693605) (lf 7674674279463350894614) (lf 7315693605) (lf 7315693605)) (lf 3162439))) (node (node (node (lf 7158066364012550996100) (lf 85766403489808) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651596) (lf 1135030259721961488) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 42336231399437) (lf 747687708499165220) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657384043480219696) (lf 9076861023945032040484) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1171471) (lf 864780749122306076) (lf 1171471) (lf 1171471)) (node (lf 64324987412501) (lf 7895981168451274506268) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470204565) (lf 7305649320498383061004) (lf 134704470204565) (lf 134704470204565)) (node (lf 14020088513050675216444) (lf 140749837107256) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 47832446984211) (lf 954868685058244672) (lf 47832446984211) (lf 47832446984211)) (node (lf 516147) (lf 9297969756748374245422) (lf 516147) (lf 516147)) (node (lf 6241755165) (lf 140747018534926) (lf 6241755165) (lf 6241755165)) (node (lf 3211553) (lf 9076861061328427384936) (lf 3211553) (lf 3211553))) (node (node (lf 303139) (lf 1144000075715018768) (lf 303139) (lf 303139)) (node (lf 1153027620231151792) (lf 8265105220901695832128) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047274567) (lf 9076734915458884042774) (lf 7047274567) (lf 7047274567)) (lf 3424597))) (node (node (node (lf 13221666949) (lf 10939367440) (lf 13221666949) (lf 13221666949)) (node (lf 26941189349391) (lf 774702703892070424) (lf 26941189349391) (lf 26941189349391)) (node (lf 7449665551) (lf 882802294390292528) (lf 7449665551) (lf 7449665551)) (node (lf 16980549845) (lf 1153052357631524902) (lf 16980549845) (lf 16980549845))) (node (node (lf 3288473615) (lf 783720904101576748) (lf 3288473615) (lf 3288473615)) (node (lf 1499191) (lf 7379562406379015110684) (lf 1499191) (lf 1499191)) (node (lf 12617969311018801217558) (lf 1153035863212032012) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 140204310388959) (lf 9002947964452679057476) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1253401) (lf 1008916280780783688) (lf 1253401) (lf 1253401)) (node (lf 4362575925) (lf 8265105211006091182126) (lf 4362575925) (lf 4362575925)) (node (lf 1153045214564942032) (lf 8707601874500905631764) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3506477)) (node (node (lf 99517413499013) (lf 95662612267024) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 1144052852273938508) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 8707610890496253411364) (lf 1908841) (lf 1908841)) (lf 3318163))) (node (node (node (lf 13356032135) (lf 139651063988240) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959783715651750) (lf 9297978751853001097240) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388905489) (lf 936856485035114564) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880247) (lf 1153030368069730352) (lf 16577880247) (lf 16577880247))) (node (node (lf 7748434236364146507923) (lf 1144008874291871788) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 9371954881531346681884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332377) (lf 7231862345302922264590) (lf 53332287332377) (lf 53332287332377)) (node (lf 1157564759124213952) (lf 8707800060372300988486) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1286299) (lf 1144031961552699459) (lf 1286299) (lf 1286299)) (node (lf 12684992669) (lf 8265042163909842763828) (lf 12684992669) (lf 12684992669)) (node (lf 1876131) (lf 6493992586751244533782) (lf 1876131) (lf 1876131)) (lf 3359035)) (node (node (lf 15637733541) (lf 900819985864507408) (lf 15637733541) (lf 15637733541)) (node (lf 1035937878814244998) (lf 1044920335097200652) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 130307833233580) (lf 9076626836764408348708) (lf 130307833233580) (lf 130307833233580)) (lf 3408241)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 15771984011) (lf 116553870311440) (lf 15771984011) (lf 15771984011)) (node (lf 128107132035269) (lf 882790749048438804) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976881) (lf 8560226089090658467876) (lf 7449976881) (lf 7449976881))) (node (node (lf 42333143965709) (lf 1008913529116033048) (lf 42333143965709) (lf 42333143965709)) (node (lf 3691421747) (lf 9298122867041077215256) (lf 3691421747) (lf 3691421747)) (node (lf 64327135158341) (lf 1130534364192292972) (lf 64327135158341) (lf 64327135158341)) (node (lf 135256306679992) (lf 1153029269094957112) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 6641530511650192507012) (lf 100066497495094) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115288703129) (lf 1008900880974053420) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728667) (lf 8560172033800502018062) (lf 1728667) (lf 1728667)) (node (lf 3277077) (lf 8781695128555888640080) (lf 3277077) (lf 3277077))) (node (node (lf 532497) (lf 1143997876691730448) (lf 532497) (lf 532497)) (node (lf 1144019871287656622) (lf 8265042170506912530496) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15906709733) (lf 8781478923887937257494) (lf 15906709733) (lf 15906709733)) (lf 3375437))) (node (node (node (lf 4630618117) (lf 107213926793232) (lf 4630618117) (lf 4630618117)) (node (lf 95119232770189) (lf 6420169582758764707864) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 1130512369127571492) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662515) (lf 7305793449980110340134) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154255887) (lf 85767007789084) (lf 3154255887) (lf 3154255887)) (node (lf 64324987297813) (lf 7084333436405832597532) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098995421161226388) (lf 7305703363693911605260) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445872513900345131228) (lf 1153052358839484472) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 84023517546404981246148614) (lf 963875879145463872) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548467) (lf 864786791067549742) (lf 1548467) (lf 1548467)) (node (lf 15101304989) (lf 6789077440436839301140) (lf 15101304989) (lf 15101304989)) (node (lf 3260709) (lf 1153055660864077932) (lf 3260709) (lf 3260709))) (node (node (lf 1400995) (lf 864785690750451728) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 9371954901322555981888) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 140747555405846) (lf 7986798663) (lf 7986798663)) (lf 3490135))) (node (node (node (lf 4764852231) (lf 116553870237712) (lf 4764852231) (lf 4764852231)) (node (lf 25841409253391) (lf 783709903146827800) (lf 25841409253391) (lf 25841409253391)) (node (lf 1504262754050555918) (lf 96767425839152) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 16443416757) (lf 8707691961886615994416) (lf 16443416757) (lf 16443416757))) (node (node (lf 5435957261) (lf 864785697394393132) (lf 5435957261) (lf 5435957261)) (node (lf 65424767508503) (lf 8265006121918684200988) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108007568553951430) (lf 1153051256375050252) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445881521099197104318) (lf 1062957271447437380) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 3825410071) (lf 123151745384515) (lf 3825410071) (lf 3825410071)) (node (lf 4094074909) (lf 9371954891426951331886) (lf 4094074909) (lf 4094074909)) (node (lf 140752589668560) (lf 8707691946493453205524) (lf 140752589668560) (lf 140752589668560)) (lf 3506479)) (node (node (lf 10846928735012479320070) (lf 1135002771930857488) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1026937276696404162) (lf 9371954913417183887446) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906726091) (lf 7305703376888051138596) (lf 15906726091) (lf 15906726091)) (lf 3473761))) (node (node (node (lf 1253509) (lf 774708756306296856) (lf 1253509) (lf 1253509)) (node (lf 8781505959233624260750) (lf 7822284261949826400280) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223433) (lf 1130531062973005892) (lf 6510223433) (lf 6510223433)) (node (lf 16577781975) (lf 8781587024572645507120) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004497941) (lf 864786796906020910) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772813337) (lf 9371729710346070769708) (lf 31339772813337) (lf 31339772813337)) (node (lf 12691760790363645214744) (lf 8560027918612425900046) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3219847) (lf 1044943972181147718) (lf 3219847) (lf 3219847))) (node (node (lf 1946329101) (lf 1144037459110920259) (lf 1946329101) (lf 1946329101)) (node (lf 4362592311) (lf 9298167918430513791028) (lf 4362592311) (lf 4362592311)) (node (lf 1892515) (lf 7674584207470803320854) (lf 1892515) (lf 1892515)) (lf 3522875)) (node (node (lf 1450149) (lf 1008906378532012048) (lf 1450149) (lf 1450149)) (node (lf 44535120453701) (lf 140747891376140) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 882795692824231972) (lf 1957999) (lf 1957999)) (lf 3277173)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 139646433067024) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044949476249747652) (lf 1062934734143586324) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315726417) (lf 9076734923155465437220) (lf 7315726417) (lf 7315726417))) (node (node (lf 95118293049483) (lf 1143997876692082712) (lf 95118293049483) (lf 95118293049483)) (node (lf 12282388627) (lf 9372080980121890029592) (lf 12282388627) (lf 12282388627)) (node (lf 64327403610133) (lf 6493893502061884063756) (lf 64327403610133) (lf 64327403610133)) (node (lf 1040507) (lf 9076689898154307928120) (lf 1040507) (lf 1040507))) (node (node (lf 7822230220957683957892) (lf 1135007172595253302) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416622745) (lf 9298122878036193493036) (lf 12416622745) (lf 12416622745)) (node (lf 6510321749) (lf 936826793724870670) (lf 6510321749) (lf 6510321749)) (node (lf 3490077) (lf 1153051260938453072) (lf 3490077) (lf 3490077))) (node (node (lf 6509797401) (lf 819740897712504848) (lf 6509797401) (lf 6509797401)) (node (lf 106115691389105) (lf 963875879145537600) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443613413) (lf 8560172038198548529174) (lf 16443613413) (lf 16443613413)) (lf 3490125))) (node (node (node (lf 1155205) (lf 98960543219728) (lf 1155205) (lf 1155205)) (node (lf 130304007577741) (lf 702645109854011416) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947084) (lf 1071946881670430756) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007157) (lf 891803991590617126) (lf 2007157) (lf 2007157))) (node (node (lf 9597698182) (lf 1008895937198424092) (lf 9597698182) (lf 9597698182)) (node (lf 134702591025301) (lf 7895990175650529263644) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106587207) (lf 1153022669072302092) (lf 48934106587207) (lf 48934106587207)) (node (lf 9335178535360133824700) (lf 8560181070686570725444) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 118207768879239) (lf 1008913531800387648) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564851) (lf 9298023799943902789678) (lf 1564851) (lf 1564851)) (node (lf 15101321431) (lf 6125057704176870785044) (lf 15101321431) (lf 15101321431)) (lf 3211559)) (node (node (lf 55528894341157) (lf 963864884028997648) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630403) (lf 9298167929425630068808) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 1153051257046138902) (lf 16577798375) (lf 16577798375)) (lf 3293529))) (node (node (node (lf 1171591) (lf 123151745310736) (lf 1171591) (lf 1171591)) (node (lf 91277957943850287122169870) (lf 9371729699350954491928) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 663629) (lf 1107982275759226928) (lf 663629) (lf 663629)) (node (lf 69826975260759) (lf 882802289893998640) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1204243) (lf 94568939356204) (lf 1204243) (lf 1204243)) (node (lf 93696104730988573316399126) (lf 8265042150715703230492) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108007568553853078) (lf 8781316789903305113614) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304359002305) (lf 8707908145663846449220) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 5972893717) (lf 963886874261880899) (lf 5972893717) (lf 5972893717)) (node (lf 8389107741) (lf 9371765743541136310324) (lf 8389107741) (lf 8389107741)) (node (lf 827459) (lf 7674728321559367811092) (lf 827459) (lf 827459)) (lf 3424565)) (node (node (lf 12282355879) (lf 900818886352863248) (lf 12282355879) (lf 12282355879)) (node (lf 1026937276495052932) (lf 698136016963354636) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8389501005) (lf 9076590807967389319204) (lf 8389501005) (lf 8389501005)) (lf 3309923))) (node (node (node (lf 109961364422788) (lf 819738699561877528) (lf 109961364422788) (lf 109961364422788)) (node (lf 3288719405) (lf 9371810764144247308312) (lf 3288719405) (lf 3288719405)) (node (lf 1835217) (lf 108862053744710) (lf 1835217) (lf 1835217)) (node (lf 17249001717) (lf 8707908134668730171440) (lf 17249001717) (lf 17249001717))) (node (node (lf 83417800140907063963435012) (lf 1008901980485435427) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1405158271937314840) (lf 9297978762848117375020) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1558312547454173258) (lf 9076536752677232869390) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 3350935) (lf 9076843028238220197958) (lf 3350935) (lf 3350935))) (node (node (lf 990895282651873428) (lf 702645106632753168) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228309039) (lf 864791189114060854) (lf 4228309039) (lf 4228309039)) (node (lf 1990851) (lf 1153012774138593302) (lf 1990851) (lf 1990851)) (lf 3473729)) (node (node (lf 1515697) (lf 105558217064464) (lf 1515697) (lf 1515697)) (node (lf 57729796874311) (lf 747682759824424974) (lf 57729796874311) (lf 57729796874311)) (node (lf 909359) (lf 9002893903664964468772) (lf 909359) (lf 909359)) (lf 3342711))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 155653) (lf 155653)) (node (lf 3154485291) (lf 1144019866924613648) (lf 3154485291) (lf 3154485291)) (node (lf 57730333810761) (lf 1044920335231418382) (lf 57730333810761) (lf 57730333810761)) (node (lf 1144045712696983726) (lf 8560181053094384680996) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11476770955) (lf 83567984533528) (lf 11476770955) (lf 11476770955)) (node (lf 4362477585) (lf 9371846792941266337816) (lf 4362477585) (lf 4362477585)) (node (lf 14430150867) (lf 1044949473161969744) (lf 14430150867) (lf 14430150867)) (node (lf 16577798329) (lf 1153051258790969392) (lf 16577798329) (lf 16577798329))) (node (node (lf 99516339626131) (lf 864790095440904244) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526455) (lf 8265006130714777223212) (lf 12953526455) (lf 12953526455)) (node (lf 1810587) (lf 8707655914397899292686) (lf 1810587) (lf 1810587)) (node (lf 3547567) (lf 1044949469739286608) (lf 3547567) (lf 3547567))) (node (node (lf 237593) (lf 864774695634010128) (lf 237593) (lf 237593)) (node (lf 1040447) (lf 9298113876334496874550) (lf 1040447) (lf 1040447)) (node (lf 7852597349) (lf 9076590800270807924758) (lf 7852597349) (lf 7852597349)) (lf 3260741))) (node (node (node (lf 1597579) (lf 83567380201488) (lf 1597579) (lf 1597579)) (node (lf 90671650296583557193433100) (lf 1008923970718318608) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128656485138570) (lf 882787998591647766) (lf 128656485138570) (lf 128656485138570)) (node (lf 1657385143260479536) (lf 140748494929956) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 94568470126730) (lf 810737553593761820) (lf 94568470126730) (lf 94568470126730)) (node (lf 64325255864371) (lf 7379472334386467536924) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726246480931749908) (lf 8559928838321111941132) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2072701) (lf 1153035866164822072) (lf 2072701) (lf 2072701))) (node (node (lf 5838675991) (lf 105564055633984) (lf 5838675991) (lf 5838675991)) (node (lf 516157) (lf 810743595539005486) (lf 516157) (lf 516157)) (node (lf 8389369941) (lf 1153035863346249742) (lf 8389369941) (lf 8389369941)) (node (lf 3473695) (lf 140753461166168) (lf 3473695) (lf 3473695))) (node (node (lf 6510092313) (lf 963856087935844368) (lf 6510092313) (lf 6510092313)) (node (lf 869299194305118384) (lf 8265096213702441074752) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369543845) (lf 936831191771381782) (lf 15369543845) (lf 15369543845)) (lf 3539279))) (node (node (node (lf 11074117765) (lf 109962102112272) (lf 11074117765) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 9371648634557661675544) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449747471) (lf 1062940781927301158) (lf 7449747471) (lf 7449747471)) (node (lf 16443662549) (lf 1153035864956862502) (lf 16443662549) (lf 16443662549))) (node (node (lf 1140973581) (lf 1135014318951071772) (lf 1140973581) (lf 1140973581)) (node (lf 9002839869819446395028) (lf 8264952078723155656732) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426781003799) (lf 8560226075896518934540) (lf 65426781003799) (lf 65426781003799)) (node (lf 14093884496544902529086) (lf 8560226106682844512324) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7896026202252887867526) (lf 1144019866924638272) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1400987) (lf 1144009971320061998) (lf 1400987) (lf 1400987)) (node (lf 1585320401323098192) (lf 7674584206371291693076) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3391789)) (node (node (lf 12148121765) (lf 819750793317302288) (lf 12148121765) (lf 12148121765)) (node (lf 55531042086981) (lf 1135024762163740748) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577781959) (lf 7305658340891777351716) (lf 16577781959) (lf 16577781959)) (lf 3473755))) (node (node (node (lf 11208351879) (lf 139646432731152) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971431) (lf 819738700165857304) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510223377) (lf 891820488761327684) (lf 6510223377) (lf 6510223377)) (node (lf 13798700558169410289718) (lf 891809489148756016) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 14161191059) (lf 1008913530458210348) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 8265105201110486532124) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348761) (lf 6125057700878335901710) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249050817) (lf 1153055658179723332) (lf 17249050817) (lf 17249050817))) (node (node (lf 12416393367) (lf 1144030862041055299) (lf 12416393367) (lf 12416393367)) (node (lf 12685058221) (lf 8265006135112823734324) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 9003074038853966594068) (lf 1925349) (lf 1925349)) (lf 3211577)) (node (node (lf 8486322024707295297670) (lf 1135006070465789968) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118210990497927) (lf 882790748511567884) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104127590573) (lf 828752497295687716) (lf 139104127590573) (lf 139104127590573)) (lf 3342697)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506557) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 1008916274136809488) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035271) (lf 1130534357884059662) (lf 128107132035271) (lf 128107132035271)) (node (lf 1144045712696983726) (lf 9076689887159191650340) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 24740152582155) (lf 954870333587488792) (lf 24740152582155) (lf 24740152582155)) (node (lf 12953460909) (lf 1143997876692156440) (lf 12953460909) (lf 12953460909)) (node (lf 8929188018558074372242) (lf 129752774836312) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140753999134952) (lf 7674728341350577111096) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 117110136316053) (lf 1135006073083625524) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515703) (lf 8265042159511796252716) (lf 1515703) (lf 1515703)) (node (lf 1826971) (lf 8781478919489890746382) (lf 1826971) (lf 1826971)) (node (lf 3358995) (lf 1107999865461997648) (lf 3358995) (lf 3358995))) (node (node (lf 204817) (lf 963853888912556048) (lf 204817) (lf 204817)) (node (lf 12819292335) (lf 900825483691229248) (lf 12819292335) (lf 12819292335)) (node (lf 7852564549) (lf 828744800714293270) (lf 7852564549) (lf 7852564549)) (lf 3211591))) (node (node (node (lf 1089541) (lf 107212852920336) (lf 1089541) (lf 1089541)) (node (lf 90673421238057828838834188) (lf 1144037459110920208) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162629) (lf 792723704772952100) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986913395) (lf 1153051257985663012) (lf 7986913395) (lf 7986913395))) (node (node (lf 1140973575) (lf 864776894858919964) (lf 1140973575) (lf 1140973575)) (node (lf 31339638464533) (lf 8264916049926136627228) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364932) (lf 7674584201973245181964) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 14020088513050138345532) (lf 9003074058645175894072) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 5838659591) (lf 954868679756505152) (lf 5838659591) (lf 5838659591)) (node (lf 417835) (lf 9371756733043346669614) (lf 417835) (lf 417835)) (node (lf 8389369885) (lf 9076861011850404134926) (lf 8389369885) (lf 8389369885)) (node (lf 3293473) (lf 9076870070726705397868) (lf 3293473) (lf 3293473))) (node (node (lf 319523) (lf 783720896249823248) (lf 319523) (lf 319523)) (node (lf 1153027620231119024) (lf 9298122889031309770816) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047274535) (lf 1153035863883120662) (lf 7047274535) (lf 7047274535)) (lf 3473749))) (node (node (node (lf 13221798021) (lf 5100822544) (lf 13221798021) (lf 13221798021)) (node (lf 26941189316623) (lf 8264916047727113371672) (lf 26941189316623) (lf 26941189316623)) (node (lf 1504262754050588742) (lf 891809493645049904) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 16980549813) (lf 1153055656166457382) (lf 16980549813) (lf 16980549813))) (node (node (lf 5435957263) (lf 878297596391964716) (lf 5435957263) (lf 5435957263)) (node (lf 31339772796967) (lf 864776895462899740) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104419557713788950) (lf 1062926485121859596) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 9445881521099734106334) (lf 9076734940747651481668) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1677910037) (lf 116553870311491) (lf 1677910037) (lf 1677910037)) (node (lf 4362575917) (lf 9298122879135705120814) (lf 4362575917) (lf 4362575917)) (node (lf 123709958095056) (lf 9076536755975767752724) (lf 123709958095056) (lf 123709958095056)) (lf 3359023)) (node (node (lf 125906229502117) (lf 954858784151683088) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 9371954912317672259668) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1621353597059760200) (lf 8781397866791225835556) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3375457))) (node (node (node (lf 1253511) (lf 734172511369134104) (lf 1253511) (lf 1253511)) (node (lf 8781442908838841073806) (lf 9371765728147973521432) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6510223437) (lf 936856482887630916) (lf 6510223437) (lf 6510223437)) (node (lf 17114783975) (lf 936845485422542896) (lf 17114783975) (lf 17114783975))) (node (node (lf 1220629) (lf 1144008871808360492) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 7084333445201925619756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287234073) (lf 7305649321597894688782) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162371) (lf 9002947965552190685254) (lf 3162371) (lf 3162371))) (node (node (lf 1269907) (lf 1135030262339436640) (lf 1269907) (lf 1269907)) (node (lf 16980091053) (lf 1008905279020564532) (lf 16980091053) (lf 16980091053)) (node (lf 1925351) (lf 6789140491931134230550) (lf 1925351) (lf 1925351)) (lf 3391803)) (node (node (lf 1450151) (lf 100060658843664) (lf 1450151) (lf 1450151)) (node (lf 8486466154191170060422) (lf 1062934733606715404) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 138554371817644) (lf 1153022670682914852) (lf 138554371817644) (lf 138554371817644)) (lf 3457393)))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (node (lf 8633859947400709554314) (lf 117653516156944) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027399365) (lf 891797948303196180) (lf 14027399365) (lf 14027399365)) (node (lf 7449944145) (lf 8707800041680603316260) (lf 7449944145) (lf 7449944145))) (node (node (lf 42334217707533) (lf 1134996726496591896) (lf 42334217707533) (lf 42334217707533)) (node (lf 12282405043) (lf 9371909843336049639448) (lf 12282405043) (lf 12282405043)) (node (lf 46734814781461) (lf 1099008061853302892) (lf 46734814781461) (lf 46734814781461)) (node (lf 140753999036600) (lf 7674737348549831868472) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 7822122132367603810436) (lf 100060658950198) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953526453) (lf 8265096202707324796972) (lf 12953526453) (lf 12953526453)) (node (lf 1663131) (lf 8707745986390446866446) (lf 1663131) (lf 1663131)) (node (lf 3162391) (lf 8781713142954398154832) (lf 3162391) (lf 3162391))) (node (node (lf 794641) (lf 774704900767711248) (lf 794641) (lf 794641)) (node (lf 1581121) (lf 9298059838636526469184) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 9076626829067826954262) (lf 16443580645) (lf 16443580645)) (lf 3391821))) (node (node (node (lf 2483200005) (lf 95668450738192) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125901) (lf 6715317487938654404632) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947140) (lf 936838892849070116) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577880243) (lf 7674728331454972461094) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154239499) (lf 107212853313564) (lf 3154239499) (lf 3154239499)) (node (lf 93091568025198314593337364) (lf 7379481341585722294300) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002017000365523092) (lf 7674638245168773726220) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445872513900345131196) (lf 1153055657374416952) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 100615582834835) (lf 963877535526600768) (lf 100615582834835) (lf 100615582834835)) (node (lf 1548459) (lf 7822284274044454305838) (lf 1548459) (lf 1548459)) (node (lf 16980353237) (lf 8707538824106122330132) (lf 16980353237) (lf 16980353237)) (lf 3309861)) (node (node (lf 1466531) (lf 900814488306286608) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 9372081002112122585152) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 9076843001849941131286) (lf 7986798631) (lf 7986798631)) (lf 3178841))) (node (node (node (lf 2617434119) (lf 117653515821072) (lf 2617434119) (lf 2617434119)) (node (lf 61026049810447) (lf 7895990173451506008088) (lf 61026049810447) (lf 61026049810447)) (node (lf 1712209) (lf 1044931880975925296) (lf 1712209) (lf 1712209)) (node (lf 139104664330421) (lf 1153022671488221232) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 44533509398541) (lf 864785690951942188) (lf 44533509398541) (lf 44533509398541)) (node (lf 65424633159703) (lf 9298023790048298139676) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917328870719638) (lf 6051198666989325418510) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9408965512754617893054) (lf 1098986069003272260) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 5972893719) (lf 138546787221571) (lf 5972893719) (lf 5972893719)) (node (lf 8389107765) (lf 9372080992216517935150) (lf 8389107765) (lf 8389107765)) (node (lf 140752589652176) (lf 8781478922788425629716) (lf 140752589652176) (lf 140752589652176)) (lf 3522863)) (node (node (lf 10847144912193109418018) (lf 1144009971319816208) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 954873085387358340) (lf 9372081014206750490710) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906726059) (lf 7674638258362913259556) (lf 15906726059) (lf 15906726059)) (lf 3490145))) (node (node (node (lf 13490135173) (lf 783715955561054232) (lf 13490135173) (lf 13490135173)) (node (lf 1450033) (lf 7896071238244798824472) (lf 1450033) (lf 1450033)) (node (lf 5436416017) (lf 1062957274601717828) (lf 5436416017) (lf 5436416017)) (node (lf 16577781943) (lf 1153035865627951152) (lf 16577781943) (lf 16577781943))) (node (node (lf 46731190542357) (lf 900815593925050414) (lf 46731190542357) (lf 46731190542357)) (node (lf 1405158271937331252) (lf 7084360466799689891884) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 12691792317210438467608) (lf 8707601871202370748430) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3285391) (lf 1098987168514900038) (lf 3285391) (lf 3285391))) (node (node (lf 10478164998020038557708) (lf 1144052854756982908) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 4362592303) (lf 9371954894725486215220) (lf 4362592303) (lf 4362592303)) (node (lf 1990891) (lf 8560027923010472411158) (lf 1990891) (lf 1990891)) (lf 3350935)) (node (node (lf 15637815461) (lf 1135007169977434128) (lf 15637815461) (lf 15637815461)) (node (lf 48933166964805) (lf 698139315632504846) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523735147) (lf 8560172045895129923620) (lf 8523735147) (lf 8523735147)) (lf 3309941)))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 963886874261880848) (lf 26941055082509) (lf 26941055082509)) (node (lf 630859) (lf 1071941933398343700) (lf 630859) (lf 630859)) (node (lf 7315726385) (lf 1153035864822644772) (lf 7315726385) (lf 7315726385))) (node (node (lf 95118293049477) (lf 774708756574732316) (lf 95118293049477) (lf 95118293049477)) (node (lf 16308953267) (lf 6420241642551826022428) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 7231763265011608305676) (lf 64327135043605) (lf 64327135043605)) (node (lf 2072827) (lf 1153030368606601272) (lf 2072827) (lf 2072827))) (node (node (lf 7822230220957885309060) (lf 1135007169977540662) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526425) (lf 9298167914032467279916) (lf 12953526425) (lf 12953526425)) (node (lf 6510321741) (lf 8560226076996030562318) (lf 6510321741) (lf 6510321741)) (node (lf 3522845) (lf 1153055658985029712) (lf 3522845) (lf 3522845))) (node (node (lf 4362313745) (lf 864776894657298448) (lf 4362313745) (lf 4362313745)) (node (lf 141300197744817) (lf 1008911876090331200) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906676933) (lf 1153029266813255702) (lf 15906676933) (lf 15906676933)) (lf 3539277))) (node (node (node (lf 1220741) (lf 100066497314832) (lf 1220741) (lf 1220741)) (node (lf 6936768500368374268044) (lf 7822122132363240767512) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939107644646129676) (lf 792724804284579878) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68727329415253) (lf 1153030367398641702) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 95667109314694) (lf 1008892084880957468) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702322458773) (lf 8264925057125391384604) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254343) (lf 7674728317161321299980) (lf 65426915254343) (lf 65426915254343)) (node (lf 2089087) (lf 8707755023276515573828) (lf 2089087) (lf 2089087))) (node (node (lf 118209782161559) (lf 1135012670153392192) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564843) (lf 9371810776238875213870) (lf 1564843) (lf 1564843)) (node (lf 17114603743) (lf 6493992585651732906004) (lf 17114603743) (lf 17114603743)) (lf 3260711)) (node (node (lf 10773132750418740527108) (lf 1008900880973791248) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1663171) (lf 9371954905720602493000) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 1153052356557783062) (lf 15638257863) (lf 15638257863)) (lf 3342681))) (node (node (node (lf 1237127) (lf 123158389325840) (lf 1237127) (lf 1237127)) (node (lf 97318524510375) (lf 7822230218754297856024) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436448785) (lf 882806690289319992) (lf 5436448785) (lf 5436448785)) (node (lf 69826975260727) (lf 9002893910262034235440) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1543675923) (lf 107213927055404) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 9298059818845317169180) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 6051207674188580175886) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249067233) (lf 9076843027138708570180) (lf 17249067233) (lf 17249067233))) (node (node (lf 48932092846101) (lf 963886881576763476) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953559221) (lf 7379562419573154644020) (lf 12953559221) (lf 12953559221)) (node (lf 827427) (lf 8560172037099036901396) (lf 827427) (lf 827427)) (lf 3359031)) (node (node (lf 15503581351) (lf 98961147199504) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 698139315498287116) (lf 1630279) (lf 1630279)) (node (lf 8389500973) (lf 1153018272636338212) (lf 8389500973) (lf 8389500973)) (lf 3178857))) (node (node (node (lf 1138699) (lf 864780748853870616) (lf 1138699) (lf 1138699)) (node (lf 4362477615) (lf 900803493458673688) (lf 4362477615) (lf 4362477615)) (node (lf 15034097864) (lf 138001997561926) (lf 15034097864) (lf 15034097864)) (node (lf 16577896681) (lf 8781695110963702595632) (lf 16577896681) (lf 16577896681))) (node (node (lf 83418980732527781374738436) (lf 1008901984982138926) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115288719541) (lf 9371765739143089799212) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827037) (lf 1153011674090078222) (lf 1827037) (lf 1827037)) (node (lf 3416479) (lf 1153049061244076102) (lf 3416479) (lf 3416479))) (node (node (lf 990895282651873420) (lf 774702701744422928) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 516151) (lf 7822284278442500816950) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 6789194535126662774806) (lf 1990819) (lf 1990819)) (lf 3522881)) (node (node (lf 1908913) (lf 954868679756480528) (lf 1908913) (lf 1908913)) (node (lf 57730333745223) (lf 792718756098211854) (lf 57730333745223) (lf 57730333745223)) (node (lf 8523735087) (lf 9076680879959936892964) (lf 8523735087) (lf 8523735087)) (lf 3449251))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 548869) (lf 548869)) (node (lf 3020251147) (lf 109956263641104) (lf 3020251147) (lf 3020251147)) (node (lf 114912455614661) (lf 1062934733740933134) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407344877742) (lf 8707755005684329529380) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 13624254603) (lf 107212584878104) (lf 13624254603) (lf 13624254603)) (node (lf 11879702701) (lf 954846689524023320) (lf 11879702701) (lf 11879702701)) (node (lf 14295916691) (lf 1062963871671484496) (lf 14295916691) (lf 14295916691)) (node (lf 17248985321) (lf 9003083061446384140336) (lf 17248985321) (lf 17248985321))) (node (node (lf 86321931657349) (lf 954870335466537012) (lf 86321931657349) (lf 86321931657349)) (node (lf 106115288719513) (lf 9298023798844391161900) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827027) (lf 8781442890692871716878) (lf 1827027) (lf 1827027)) (node (lf 3383707) (lf 1062963868517204048) (lf 3383707) (lf 3383707))) (node (node (lf 237585) (lf 900803493189845008) (lf 237585) (lf 237585)) (node (lf 12953575607) (lf 9371900852629469298742) (lf 12953575607) (lf 12953575607)) (node (lf 7047258181) (lf 7231952421693516349462) (lf 7047258181) (lf 7047258181)) (lf 3293509))) (node (node (node (lf 1335443) (lf 107212584452112) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307651620) (lf 1135024762163740688) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388921925) (lf 85222218203158) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657385143260282928) (lf 8781695104366632828964) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 774704907278172292) (lf 819744752848519196) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 29140480991253) (lf 774704902915325980) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470319301) (lf 6051198665889813790732) (lf 134704470319301) (lf 134704470319301)) (node (lf 14020088513050675347548) (lf 1071957873766629432) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 47832447000599) (lf 105558217089088) (lf 47832447000599) (lf 47832447000599)) (node (lf 499763) (lf 7822230230848925761582) (lf 499763) (lf 499763)) (node (lf 6241820701) (lf 1062927584633487374) (lf 6241820701) (lf 6241820701)) (node (lf 3490079) (lf 140753863868504) (lf 3490079) (lf 3490079))) (node (node (lf 6510092305) (lf 1008892084880637968) (lf 6510092305) (lf 6510092305)) (node (lf 9445602264933595545776) (lf 9298113881832055013440) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9003074085041038983332) (lf 8707800033984021921814) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375445))) (node (node (node (lf 13221601413) (lf 109955995164688) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 7084324427007554584600) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449698375) (lf 1071947981182058534) (lf 7449698375) (lf 7449698375)) (node (lf 16443662517) (lf 140748629147686) (lf 16443662517) (lf 16443662517))) (node (node (lf 26939175854093) (lf 1144003926019784732) (lf 26939175854093) (lf 26939175854093)) (node (lf 9002857884217955877012) (lf 7084369465202851627036) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 8707800028486463782924) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304358953199) (lf 8707800059272789360708) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 963870386017198214) (lf 1144021520621748288) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9224227824150015983770) (lf 8265096203806836424750) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 141302345490641) (lf 738671708655091732) (lf 141302345490641) (lf 141302345490641)) (lf 3440941)) (node (node (lf 15369347237) (lf 864786790262095888) (lf 15369347237) (lf 15369347237)) (node (lf 46734412128261) (lf 1135030259721961548) (lf 46734412128261) (lf 46734412128261)) (node (lf 16577781927) (lf 7674593222366639472676) (lf 16577781927) (lf 16577781927)) (lf 3490139))) (node (node (node (lf 13355835527) (lf 139648916504592) (lf 13355835527) (lf 13355835527)) (node (lf 131403384938639) (lf 7896026202248525037592) (lf 131403384938639) (lf 131403384938639)) (node (lf 663569) (lf 891820486613844036) (lf 663569) (lf 663569)) (node (lf 17114783987) (lf 8707755012281399296048) (lf 17114783987) (lf 17114783987))) (node (node (lf 14161207443) (lf 1135001675037114412) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 9298122869240100470812) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106505241) (lf 6493992582353198022670) (lf 48934106505241) (lf 48934106505241)) (node (lf 141304224555201) (lf 936857580050448454) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 12416393365) (lf 1008923970718318659) (lf 12416393365) (lf 12416393365)) (node (lf 12685058205) (lf 9298023803242437673012) (lf 12685058205) (lf 12685058205)) (node (lf 1990885) (lf 9076861015148939018260) (lf 1990885) (lf 1990885)) (lf 3277113)) (node (node (lf 11879637157) (lf 1144013269854748688) (lf 11879637157) (lf 11879637157)) (node (lf 127008023044231) (lf 891797947766325260) (lf 127008023044231) (lf 127008023044231)) (node (lf 138554371817700) (lf 8560118002699601379364) (lf 138554371817700) (lf 138554371817700)) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 3539325) (lf 1106053) (lf 1106053)) (node (lf 11745452171) (lf 1135017065582231568) (lf 11745452171) (lf 11745452171)) (node (lf 14027399367) (lf 140747891392526) (lf 14027399367) (lf 14027399367)) (node (lf 7449976937) (lf 1153030367264423972) (lf 7449976937) (lf 7449976937))) (node (node (lf 24740957888523) (lf 963853888912908312) (lf 24740957888523) (lf 24740957888523)) (node (lf 105564995961004) (lf 9371900836136794882072) (lf 105564995961004) (lf 105564995961004)) (node (lf 1744981) (lf 1062977065811017832) (lf 1744981) (lf 1744981)) (node (lf 1153056760913526968) (lf 882806687940509752) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 99516339626117) (lf 1144013272338382900) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639129) (lf 954857684640301100) (lf 12416639129) (lf 12416639129)) (node (lf 1728715) (lf 7305793436785970806798) (lf 1728715) (lf 1728715)) (node (lf 3391763) (lf 140751447720016) (lf 3391763) (lf 3391763))) (node (node (lf 532505) (lf 1008889885857349648) (lf 532505) (lf 532505)) (node (lf 17114325175) (lf 7822320312737077985344) (lf 17114325175) (lf 17114325175)) (node (lf 7852564517) (lf 8560117995003019984918) (lf 7852564517) (lf 7852564517)) (lf 3260743))) (node (node (node (lf 1409392645) (lf 94568939094032) (lf 1409392645) (lf 1409392645)) (node (lf 90673421238059478307602444) (lf 1144052852273938448) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388872717) (lf 882795697320525860) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577896691) (lf 7231916401692590342182) (lf 16577896691) (lf 16577896691))) (node (node (lf 3154255887) (lf 878307490923020316) (lf 3154255887) (lf 3154255887)) (node (lf 64325255864357) (lf 9297933718055750565916) (lf 64325255864357) (lf 64325255864357)) (node (lf 990909030104334484) (lf 738667310608580620) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 114852565098911132447113276) (lf 9076861034940148318264) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5838921751) (lf 954870336271843392) (lf 5838921751) (lf 5838921751)) (node (lf 11585104751533025017898) (lf 8264961095818015064110) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15101305045) (lf 1153051256509267982) (lf 15101305045) (lf 15101305045)) (node (lf 3178789) (lf 1153052362329145452) (lf 3178789) (lf 3178789))) (node (node (lf 1351843) (lf 810742494416699408) (lf 1351843) (lf 1351843)) (node (lf 1153027620096901296) (lf 9371909865326282195008) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7986864231) (lf 1044917583902081046) (lf 7986864231) (lf 7986864231)) (lf 3359063))) (node (node (node (lf 1543626759) (lf 13086851088) (lf 1543626759) (lf 1543626759)) (node (lf 61026184060967) (lf 9297933715856727310360) (lf 61026184060967) (lf 61026184060967)) (node (lf 1504246260973486094) (lf 1130512369932877872) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 16443547861) (lf 7305739412282139934768) (lf 16443547861) (lf 16443547861))) (node (node (lf 44533509398543) (lf 810742501865848876) (lf 44533509398543) (lf 44533509398543)) (node (lf 31339772698647) (lf 7822284264148849655836) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419007622332438) (lf 8707908114877520871436) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9445881521099734106302) (lf 1153035866970128452) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 31337759301653) (lf 117653516156995) (lf 31337759301653) (lf 31337759301653)) (node (lf 8389140541) (lf 9371909855430677545006) (lf 8389140541) (lf 8389140541)) (node (lf 140752589668572) (lf 8707655917696434176020) (lf 140752589668572) (lf 140752589668572)) (lf 3408175)) (node (node (lf 8412526040113556504708) (lf 963865983540641808) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377215173) (lf 9372081013107238862932) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908937) (lf 1153012775078117412) (lf 1908937) (lf 1908937)) (lf 3408225))) (node (node (node (lf 13490135175) (lf 702645109250031640) (lf 13490135175) (lf 13490135175)) (node (lf 8781505959783715651726) (lf 7379562404179991855128) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750395921) (lf 107762542116932) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114783959) (lf 8560226095687728234544) (lf 17114783959) (lf 17114783959))) (node (node (lf 29139004465171) (lf 810743601377476654) (lf 29139004465171) (lf 29139004465171)) (node (lf 1515577) (lf 7822203208151649861676) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438565960) (lf 7674584203072756809742) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3187075) (lf 9076734941847163109446) (lf 3187075) (lf 3187075))) (node (node (lf 1269899) (lf 1135030259721961539) (lf 1269899) (lf 1269899)) (node (lf 16980091037) (lf 1144013269854945332) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 7231862349700968775702) (lf 1990887) (lf 1990887)) (lf 3473723)) (node (node (lf 1515687) (lf 954863182198259728) (lf 1515687) (lf 1515687)) (node (lf 1035945575395639430) (lf 1071941932861472780) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1135037413930598572) (lf 7305793448880598712356) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 123151745384464) (lf 1417261) (lf 1417261)) (node (lf 15638012101) (lf 936833944576983060) (lf 15638012101) (lf 15638012101)) (node (lf 7449944113) (lf 8781587017975575740452) (lf 7449944113) (lf 7449944113))) (node (node (lf 42334217805837) (lf 1134990677303123992) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170899) (lf 9298167903037351002136) (lf 12148170899) (lf 12148170899)) (node (lf 64327403610181) (lf 5460875833932270125068) (lf 64327403610181) (lf 64327403610181)) (node (lf 140753864818872) (lf 891813887195267128) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 7822230220957885309074) (lf 1008906383028650038) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416622745) (lf 9371900847131911159852) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956932425629850) (lf 8781532962685419290638) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3277079) (lf 9003074071839315427408) (lf 3277079) (lf 3277079))) (node (node (lf 794689) (lf 783712100156669968) (lf 794689) (lf 794689)) (node (lf 4362543153) (lf 9371846814931498893376) (lf 4362543153) (lf 4362543153)) (node (lf 15638241477) (lf 1153022669743390742) (lf 15638241477) (lf 15638241477)) (lf 3440973))) (node (node (node (lf 4630683653) (lf 107214061027344) (lf 4630683653) (lf 4630683653)) (node (lf 103915728511141) (lf 7084252369413516525592) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344237589254090412032012) (lf 1044925283906158628) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16309182643) (lf 882796792335859750) (lf 16309182643) (lf 16309182643))) (node (node (lf 385039) (lf 963856087936163868) (lf 385039) (lf 385039)) (node (lf 93091568025196665124454420) (lf 783712102170083356) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1098999269653250196) (lf 8707655913298387664908) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9445872513900345000124) (lf 7674737355146901635140) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118207768879251) (lf 1008911880586788928) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548443) (lf 7896071250339426730030) (lf 1548443) (lf 1548443)) (node (lf 14832803997) (lf 9002686729286012026900) (lf 14832803997) (lf 14832803997)) (lf 3326245)) (node (node (lf 1351717) (lf 94563100622864) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 1008916274136842312) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 1153049058022850582) (lf 6912794663) (lf 6912794663)) (lf 3211609))) (node (node (node (lf 4764917767) (lf 117660831105040) (lf 4764917767) (lf 4764917767)) (node (lf 61026049777679) (lf 8264925054926368129048) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448841) (lf 1062946279485440048) (lf 5436448841) (lf 5436448841)) (node (lf 9298262528114529304756) (lf 7305793455477668479024) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5436219409) (lf 878307491996762156) (lf 5436219409) (lf 5436219409)) (node (lf 93694038668630720082395158) (lf 9371810766343270563868) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553951382) (lf 6493920524759159963662) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249067261) (lf 1107993268392230980) (lf 17249067261) (lf 17249067261))) (node (node (lf 48932092846103) (lf 138551552344140) (lf 48932092846103) (lf 48932092846103)) (node (lf 4094009373) (lf 8264961099116549947444) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 1153022669609173012) (lf 843877) (lf 843877)) (lf 3375413)) (node (node (lf 10847144907794593103878) (lf 819754091852234768) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1026930679425286276) (lf 9372081019704308629600) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9224444023324234301610) (lf 792723700276658212) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3514795))) (node (node (node (lf 1646725) (lf 810737553325326360) (lf 1646725) (lf 1646725)) (node (lf 35737416622125) (lf 8265006119719660945432) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510223377) (lf 1071964473856475204) (lf 6510223377) (lf 6510223377)) (node (lf 16577650871) (lf 1107982273275953200) (lf 16577650871) (lf 16577650871))) (node (node (lf 46732801155093) (lf 95668450983982) (lf 46732801155093) (lf 46732801155093)) (node (lf 1405154423445291032) (lf 7822230229749414133804) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 12691792317210304249880) (lf 8781388847497343172622) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3293443) (lf 1107994367903858758) (lf 3293443) (lf 3293443))) (node (node (lf 846763051944411276) (lf 1144052852273938499) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 532543) (lf 9372080995515052818484) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 9076536757075279380502) (lf 1925315) (lf 1925315)) (lf 3375425)) (node (node (lf 1515685) (lf 1144014369366392848) (lf 1515685) (lf 1515685)) (node (lf 57729259987013) (lf 698140415144149006) (lf 57729259987013) (lf 57729259987013)) (node (lf 1040495) (lf 8707745998485074772004) (lf 1040495) (lf 1040495)) (lf 3162487)))) (node (node (node (node (lf 1597575) (lf 109962102112323) (lf 1597575) (lf 1597575)) (node (lf 59926672416805) (lf 1008922871206674448) (lf 59926672416805) (lf 59926672416805)) (node (lf 7181279307) (lf 747682760361295894) (lf 7181279307) (lf 7181279307)) (node (lf 7315529777) (lf 1044925280483475492) (lf 7315529777) (lf 7315529777))) (node (node (lf 774704907278172292) (lf 878296495806578716) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8929043885775664726162) (lf 6641602571436743295004) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632900) (lf 7305550241306580729868) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2089211) (lf 936849883469054008) (lf 2089211) (lf 2089211))) (node (node (lf 1237015) (lf 1144014371850010678) (lf 1237015) (lf 1237015)) (node (lf 1581241) (lf 9371954890327439704108) (lf 1581241) (lf 1581241)) (node (lf 8389402717) (lf 8707800029585975410702) (lf 8389402717) (lf 8389402717)) (node (lf 3359007) (lf 1108013059601662040) (lf 3359007) (lf 3359007))) (node (node (lf 6509797393) (lf 900805692213133328) (lf 6509797393) (lf 6509797393)) (node (lf 106115557171377) (lf 1135012667535753280) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906676901) (lf 7674737329858134196246) (lf 15906676901) (lf 15906676901)) (lf 3359055))) (node (node (node (lf 1351813) (lf 105564055535632) (lf 1351813) (lf 1351813)) (node (lf 8707709976289488486564) (lf 7895909108658213191704) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114897932) (lf 882796796832153638) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727329169461) (lf 936839987864404006) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11678113930) (lf 1008913529384468508) (lf 11678113930) (lf 11678113930)) (node (lf 6936804533563976614036) (lf 9297942725255005323292) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 882782498684698636) (lf 48934106488855) (lf 48934106488855)) (node (lf 1720444884832141422) (lf 9002902928456405270596) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 819738705199775878) (lf 1135012667535679552) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1564827) (lf 8265042160611307880494) (lf 1564827) (lf 1564827)) (node (lf 17114587351) (lf 6789140490831622602772) (lf 17114587351) (lf 17114587351)) (lf 3309863)) (node (node (lf 10773348927599370608674) (lf 1135001672419213328) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1728707) (lf 1008922871206674508) (lf 1728707) (lf 1728707)) (node (lf 16577847527) (lf 1153055655092715542) (lf 16577847527) (lf 16577847527)) (lf 3359067))) (node (node (node (lf 1368199) (lf 138549404860432) (lf 1368199) (lf 1368199)) (node (lf 131403519221931) (lf 8264952076524132401176) (lf 131403519221931) (lf 131403519221931)) (node (lf 663625) (lf 1130511270958104632) (lf 663625) (lf 663625)) (node (lf 69826975162455) (lf 9076680886557006659632) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10109185075051545919507) (lf 963877534184423468) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 135802102669463) (lf 9371846795140289593372) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106603593) (lf 6493929531958414721038) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249067201) (lf 1153049061109858372) (lf 17249067201) (lf 17249067201))) (node (node (lf 5973155865) (lf 1008922875703066708) (lf 5973155865) (lf 5973155865)) (node (lf 12953559213) (lf 864790089602433076) (lf 12953559213) (lf 12953559213)) (node (lf 942183) (lf 1153029266679037972) (lf 942183) (lf 942183)) (lf 3424567)) (node (node (lf 100617059360903) (lf 954862082686615568) (lf 100617059360903) (lf 100617059360903)) (node (lf 5839069255) (lf 738675560435449868) (lf 5839069255) (lf 5839069255)) (node (lf 7315497005) (lf 7231952429390097743908) (lf 7315497005) (lf 7315497005)) (lf 3211625))) (node (node (node (lf 1006739467) (lf 864774695835664408) (lf 1006739467) (lf 1006739467)) (node (lf 3288719377) (lf 7896107267041817853976) (lf 3288719377) (lf 3288719377)) (node (lf 15034097864) (lf 1044943975603830854) (lf 15034097864) (lf 15034097864)) (node (lf 16577896633) (lf 8781713125362212110384) (lf 16577896633) (lf 16577896633))) (node (node (lf 83418980840614172431630340) (lf 1008901980485607470) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416639157) (lf 7379562415175108132908) (lf 12416639157) (lf 12416639157)) (node (lf 1810643) (lf 6494001589552452780046) (lf 1810643) (lf 1810643)) (node (lf 3449251) (lf 9076861042636729712710) (lf 3449251) (lf 3449251))) (node (node (lf 8117414155484147122316) (lf 783709901133381648) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341879) (lf 8265006136212335362102) (lf 8523341879) (lf 8523341879)) (node (lf 8929278100447367282850) (lf 7305703369191469744150) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3547567)) (node (node (lf 1908921) (lf 963875879145439248) (lf 1908921) (lf 1908921)) (node (lf 48933703852101) (lf 882790748645785614) (lf 48933703852101) (lf 48933703852101)) (node (lf 140203773485231) (lf 1153029267752779812) (lf 140203773485231) (lf 140203773485231)) (lf 3187075))))) (node (node (node (node (node (lf 548871) (lf 3441021) (lf 548871) (lf 548871)) (node (lf 7181017131) (lf 954873077803057168) (lf 7181017131) (lf 7181017131)) (node (lf 128106595147973) (lf 1071941932995690510) (lf 128106595147973) (lf 128106595147973)) (node (lf 139654017663150) (lf 8781541981979301953572) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 7453250302387237781643) (lf 954852741401444376) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 106114751783085) (lf 963853888912982040) (lf 106114751783085) (lf 106114751783085)) (node (lf 16309215443) (lf 1071971070926241872) (lf 16309215443) (lf 16309215443)) (node (lf 17248985273) (lf 1153052358302613552) (lf 17248985273) (lf 17248985273))) (node (node (lf 99516339658901) (lf 1008905283517022260) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526455) (lf 9371810775139363586092) (lf 12953526455) (lf 12953526455)) (node (lf 1827019) (lf 1153018271159943182) (lf 1827019) (lf 1827019)) (node (lf 3195149) (lf 1071971067906162768) (lf 3195149) (lf 3195149))) (node (node (lf 532509) (lf 83567984181264) (lf 532509) (lf 532509)) (node (lf 12953575599) (lf 9298167919530025418806) (lf 12953575599) (lf 12953575599)) (node (lf 7047258149) (lf 7305739397988488773654) (lf 7047258149) (lf 7047258149)) (lf 3342661))) (node (node (node (lf 1597587) (lf 89620666875920) (lf 1597587) (lf 1597587)) (node (lf 90673421184014633310388236) (lf 1144031961552699408) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 59928551710789) (lf 1062934734277804054) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657385142991847472) (lf 9003074047650059616292) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 94568470126724) (lf 819740898585133084) (lf 94568470126724) (lf 94568470126724)) (node (lf 64324987412517) (lf 7822194192156302082076) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206597) (lf 7231862344203410636812) (lf 134705007206597) (lf 134705007206597)) (node (lf 14020088513050675347516) (lf 1107986671322464312) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5838659603) (lf 107215269232704) (lf 5838659603) (lf 5838659603)) (node (lf 499755) (lf 8264952088618760306734) (lf 499755) (lf 499755)) (node (lf 8389369933) (lf 1071934784022446094) (lf 8389369933) (lf 8389369933)) (node (lf 3522847) (lf 8781713156148537688168) (lf 3522847) (lf 3522847))) (node (node (lf 10625756967207180632080) (lf 1134992876326060048) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 1153027620231151800) (lf 9371900858127027437632) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986815079) (lf 8781587010278994346006) (lf 7986815079) (lf 7986815079)) (lf 3391829))) (node (node (node (lf 11074183301) (lf 109964249595920) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 7379472332187444281368) (lf 1433647) (lf 1433647)) (node (lf 5033746447) (lf 828759098861748272) (lf 5033746447) (lf 5033746447)) (node (lf 16980549861) (lf 9076861025044543668262) (lf 16980549861) (lf 16980549861))) (node (node (lf 44531361898509) (lf 1144000075715338268) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857885867424645268) (lf 8264961085922410414108) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104419557713788998) (lf 8781587004781436207116) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 141304358887615) (lf 8781587035567761784900) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 963870385950048390) (lf 1008916274136809539) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548349) (lf 9371900848231422787630) (lf 1548349) (lf 1548349)) (node (lf 141302345474257) (lf 8560027921910960783380) (lf 141302345474257) (lf 141302345474257)) (lf 3457325)) (node (node (lf 15369412773) (lf 900815587817930768) (lf 15369412773) (lf 15369412773)) (node (lf 97926681079912863791333380) (lf 1144037459110920268) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 747687704002871332) (lf 15503777959) (lf 15503777959)) (lf 3539291))) (node (node (node (lf 13355901063) (lf 139646432993296) (lf 13355901063) (lf 13355901063)) (node (lf 7010555477762724118670) (lf 8264961083723387158552) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436448841) (lf 1130512371275055172) (lf 5436448841) (lf 5436448841)) (node (lf 16577880279) (lf 9076689893756261417008) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161436819) (lf 1135014320024813612) (lf 14161436819) (lf 14161436819)) (node (lf 9076626847213796245654) (lf 9298167905236374257692) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332425) (lf 6789140487533087719438) (lf 53332287332425) (lf 53332287332425)) (node (lf 17248821441) (lf 8560226107782356140102) (lf 17248821441) (lf 17248821441))) (node (node (lf 101165338640532) (lf 1135024762163740739) (lf 101165338640532) (lf 101165338640532)) (node (lf 16980091061) (lf 9371810779537410097204) (lf 16980091061) (lf 16980091061)) (node (lf 1876163) (lf 6125057705276382412822) (lf 1876163) (lf 1876163)) (lf 3309881)) (node (node (lf 1368229) (lf 864791188308672528) (lf 1368229) (lf 1368229)) (node (lf 963880284776317062) (lf 936833944040112140) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1135037413930598572) (lf 8707691955289546227748) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3375473)))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1138821) (lf 1138821)) (node (lf 15772016811) (lf 1144024264971190288) (lf 15772016811) (lf 15772016811)) (node (lf 15638012103) (lf 792718756500865044) (lf 15638012103) (lf 15638012103)) (node (lf 7449976913) (lf 936838888352776228) (lf 7449976913) (lf 7449976913))) (node (node (lf 24740957921293) (lf 1008889885857701912) (lf 24740957921293) (lf 24740957921293)) (node (lf 1466419) (lf 8265105198911463276568) (lf 1466419) (lf 1466419)) (node (lf 48933972369477) (lf 1071986464089030764) (lf 48933972369477) (lf 48933972369477)) (node (lf 140753999134904) (lf 8560172056890246201400) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 117110136348821) (lf 1144013269854871604) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526453) (lf 963864884029259820) (lf 12953526453) (lf 12953526453)) (node (lf 2056403) (lf 7674728318260832927758) (lf 2056403) (lf 2056403)) (node (lf 3195157) (lf 8707908152260916215888) (lf 3195157) (lf 3195157))) (node (node (lf 794649) (lf 1134990677302771728) (lf 794649) (lf 794649)) (node (lf 17114325167) (lf 7896107289032050409536) (lf 17114325167) (lf 17114325167)) (node (lf 6778560549) (lf 8707691947592964833302) (lf 6778560549) (lf 6778560549)) (lf 3293511))) (node (node (node (lf 2483134469) (lf 94562496643088) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 6346382606463792283672) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162573) (lf 891802896575283236) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443662547) (lf 1153018272770555942) (lf 16443662547) (lf 16443662547))) (node (node (lf 139279) (lf 900809546141335580) (lf 139279) (lf 139279)) (node (lf 64325255864341) (lf 9371720694350722990108) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653364884) (lf 8707601870102859120652) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141304224719085) (lf 1153051259327840312) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 47832446984199) (lf 963875884313002048) (lf 47832446984199) (lf 47832446984199)) (node (lf 1564861) (lf 9297978763947629002798) (lf 1564861) (lf 1564861)) (node (lf 16980386013) (lf 1153052356020912142) (lf 16980386013) (lf 16980386013)) (node (lf 3195173) (lf 9076897092324469669996) (lf 3195173) (lf 3195173))) (node (node (lf 1368227) (lf 819749693805658128) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 9298167925027583557696) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 1071939182068957206) (lf 7449927719) (lf 7449927719)) (lf 3424599))) (node (node (node (lf 2617368583) (lf 116559171977232) (lf 2617368583) (lf 2617368583)) (node (lf 61026184060943) (lf 7379481339386699038744) (lf 61026184060943) (lf 61026184060943)) (node (lf 1504262754050588686) (lf 936845489918836784) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 16443547829) (lf 828759094365454384) (lf 16443547829) (lf 16443547829))) (node (node (lf 3288473613) (lf 819749701120606252) (lf 3288473613) (lf 3288473613)) (node (lf 65424767508519) (lf 7896071240443822080028) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 9076861010750892507148) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445881521099733975230) (lf 1044942872669519940) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 48929945346069) (lf 123156241842252) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094074925) (lf 9298167915131978907694) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214564942032) (lf 7674674278363839266836) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3457327)) (node (node (lf 1368103) (lf 1008901980485435408) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 9298167937122211463254) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040960235) (lf 7231916400593078714404) (lf 16040960235) (lf 16040960235)) (lf 3440993))) (node (node (node (lf 1646727) (lf 878287699444989976) (lf 1646727) (lf 1646727)) (node (lf 8781505959783715618958) (lf 864774696439644184) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436448785) (lf 1044942876092203076) (lf 5436448785) (lf 5436448785)) (node (lf 17114783927) (lf 8707800048277673082928) (lf 17114783927) (lf 17114783927))) (node (node (lf 46732801122323) (lf 819750800632234030) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737953558581) (lf 8264925065921484406828) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691792317210438565912) (lf 738668410120208398) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3195139) (lf 1153035867104346182) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 1144037461594194016) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 9371900851529957670964) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 7305649325995941199894) (lf 1892547) (lf 1892547)) (lf 3506491)) (node (node (lf 1908903) (lf 963870381587218448) (lf 1908903) (lf 1908903)) (node (lf 1646665) (lf 1098963530625744908) (lf 1646665) (lf 1646665)) (node (lf 138554371768492) (lf 7674728330355460833316) (lf 138554371768492) (lf 138554371768492)) (lf 3195253)))) (node (node (node (node (lf 1138823) (lf 3473791) (lf 1138823) (lf 1138823)) (node (lf 26941055131685) (lf 138546787221520) (lf 26941055131685) (lf 26941055131685)) (node (lf 15638077641) (lf 85222083985428) (lf 15638077641) (lf 15638077641)) (node (lf 7449747505) (lf 9002947946860493013028) (lf 7449747505) (lf 7449747505))) (node (node (lf 81000833945388945089052676) (lf 1144003925751349272) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16308936883) (lf 9371954879332323426328) (lf 16308936883) (lf 16308936883)) (node (lf 48933972254741) (lf 6051171644292049518604) (lf 48933972254741) (lf 48933972254741)) (node (lf 1024123) (lf 8560181064089500958776) (lf 1024123) (lf 1024123))) (node (node (lf 7822230218758660702340) (lf 1008906378532118582) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515701) (lf 8265105209906579554348) (lf 1515701) (lf 1515701)) (node (lf 1810525) (lf 1153029266276384782) (lf 1810525) (lf 1810525)) (node (lf 3326231) (lf 9076861048134287851600) (lf 3326231) (lf 3326231))) (node (node (lf 1946361873) (lf 810733698323546128) (lf 1946361873) (lf 1946361873)) (node (lf 11806208975238779568176) (lf 954868679756578880) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241445) (lf 7305793441184017317910) (lf 15638241445) (lf 15638241445)) (lf 3457357))) (node (node (node (lf 4630814725) (lf 98966985670672) (lf 4630814725) (lf 4630814725)) (node (lf 97318390243469) (lf 7379400274593406222360) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827885064449117683724) (lf 1062939682415673380) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9224480056519836713138) (lf 1153029267886997542) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95667109314694) (lf 963877533110681628) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702322573461) (lf 7822203199355556839452) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 8707691942095406694412) (lf 1761367) (lf 1761367)) (node (lf 9445872513899808129212) (lf 891820484265033796) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 100615582834823) (lf 1008911876090257472) (lf 100615582834823) (lf 100615582834823)) (node (lf 2056381) (lf 8265006131814288850990) (lf 2056381) (lf 2056381)) (node (lf 16980353181) (lf 1153003977911222292) (lf 16980353181) (lf 16980353181)) (lf 3162407)) (node (node (lf 29140078338053) (lf 954857684640038928) (lf 29140078338053) (lf 29140078338053)) (node (lf 1614019) (lf 1135017065582264392) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 9076861016248450646038) (lf 16040927463) (lf 16040927463)) (lf 3277145))) (node (node (node (lf 4765048839) (lf 123156241842192) (lf 4765048839) (lf 4765048839)) (node (lf 91276186993368266130636814) (lf 9297942723055982067736) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 6510223437) (lf 1071953478740197424) (lf 6510223437) (lf 6510223437)) (node (lf 2023543) (lf 7674728336952530599984) (lf 2023543) (lf 2023543))) (node (node (lf 10035389090457605750796) (lf 900814494413422636) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 93696104730989123407855638) (lf 900805692481929244) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108003719927611542) (lf 8707529813608332689422) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304359002337) (lf 140750642413636) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 3825410069) (lf 139646433067075) (lf 3825410069) (lf 3825410069)) (node (lf 8389107757) (lf 9297978767246163886132) (lf 8389107757) (lf 8389107757)) (node (lf 942181) (lf 7305793440084505690132) (lf 942181) (lf 942181)) (lf 3391797)) (node (node (lf 10847144912192639614982) (lf 864790088797028368) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670170696942895236) (lf 129752774959212) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941613) (lf 8707655926492527198244) (lf 1941613) (lf 1941613)) (lf 3195235))) (node (node (node (lf 1646745) (lf 819744752580083736) (lf 1646745) (lf 1646745)) (node (lf 26941189365777) (lf 9298023787849274884120) (lf 26941189365777) (lf 26941189365777)) (node (lf 1712328) (lf 140750642962500) (lf 1712328) (lf 1712328)) (node (lf 9372058511608756486326) (lf 140749300236336) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 46732801187861) (lf 107214061273134) (lf 46732801187861) (lf 46732801187861)) (node (lf 1405158271937331224) (lf 8264961094718503436332) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 761931) (lf 9002749776382260445198) (lf 761931) (lf 761931)) (node (lf 3318163) (lf 140750776631366) (lf 3318163) (lf 3318163))) (node (node (lf 990878240020267148) (lf 1144052856904466556) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8523358271) (lf 7379562420672666271798) (lf 8523358271) (lf 8523358271)) (node (lf 1925283) (lf 1153011674626949142) (lf 1925283) (lf 1925283)) (lf 3408193)) (node (node (lf 1908901) (lf 900825483422728208) (lf 1908901) (lf 1908901)) (node (lf 48933703852103) (lf 738675560569667598) (lf 48933703852103) (lf 48933703852103)) (node (lf 8523735087) (lf 8781532974780047196196) (lf 8523735087) (lf 8523735087)) (lf 3309943)))) (node (node (node (node (lf 1204363) (lf 83565232717840) (lf 1204363) (lf 1204363)) (node (lf 59926672416781) (lf 1135023662652096528) (lf 59926672416781) (lf 59926672416781)) (node (lf 5167996939) (lf 792718756635082774) (lf 5167996939) (lf 5167996939)) (node (lf 7047094321) (lf 1062939679261392932) (lf 7047094321) (lf 7047094321))) (node (node (lf 85771370446980) (lf 783715955829489692) (lf 85771370446980) (lf 85771370446980)) (node (lf 1482805) (lf 6715389547731715719196) (lf 1482805) (lf 1482805)) (node (lf 102762089264516544363790356) (lf 7674485122781442850828) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2056435) (lf 8560226100085774745656) (lf 2056435) (lf 2056435))) (node (node (lf 1677910035) (lf 900825489529700416) (lf 1677910035) (lf 1677910035)) (node (lf 12953526425) (lf 6715425586424339398702) (lf 12953526425) (lf 12953526425)) (node (lf 6510321693) (lf 8781587005880947834894) (lf 6510321693) (lf 6510321693)) (node (lf 3408159) (lf 1108015258624950360) (lf 3408159) (lf 3408159))) (node (node (lf 6510092317) (lf 85767007469584) (lf 6510092317) (lf 6510092317)) (node (lf 141300197728433) (lf 1144019866924712000) (lf 141300197728433) (lf 141300197728433)) (node (lf 16443547845) (lf 8560181045397803286550) (lf 16443547845) (lf 16443547845)) (lf 3408207))) (node (node (node (lf 1613957) (lf 105557613084688) (lf 1613957) (lf 1613957)) (node (lf 8707655931444491223180) (lf 8264843990133075312664) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449747527) (lf 936839992360697894) (lf 7449747527) (lf 7449747527)) (node (lf 13724904574675183108148) (lf 8560226090190170095654) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 11678113926) (lf 1134996726765027356) (lf 11678113926) (lf 11678113926)) (node (lf 9002857885867424759972) (lf 9371729701549977747484) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254295) (lf 8560172032700990390284) (lf 65426915254295) (lf 65426915254295)) (node (lf 1720444884832141374) (lf 1153030369411907652) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 963853893275631750) (lf 1135014321366990912) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1466539) (lf 9371846805035894243374) (lf 1466539) (lf 1466539)) (node (lf 1843297) (lf 7231862348601457147924) (lf 1843297) (lf 1843297)) (lf 3326247)) (node (node (lf 10773348923200854310916) (lf 1144008871808172048) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1613893) (lf 1135023662652096588) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 1153056754604359702) (lf 16040911047) (lf 16040911047)) (lf 3391835))) (node (node (node (lf 1630343) (lf 138546787147792) (lf 1630343) (lf 1630343)) (node (lf 97318524477583) (lf 7084369463003828371480) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436416017) (lf 1130512370469748792) (lf 5436416017) (lf 5436416017)) (node (lf 69826975031351) (lf 1153029268558086192) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10134659219) (lf 1008900885470511148) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 963856087936237596) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603545) (lf 6789077437138304417806) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304358772929) (lf 9076861041537218084932) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10268893333) (lf 1008922871206674499) (lf 10268893333) (lf 10268893333)) (node (lf 12953559197) (lf 7822284277342989189172) (lf 12953559197) (lf 12953559197)) (node (lf 106994141370981130044981282) (lf 936830092259754004) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506487)) (node (node (lf 127005875364007) (lf 963869282075574288) (lf 127005875364007) (lf 127005875364007)) (node (lf 6912925767) (lf 747682759690207244) (lf 6912925767) (lf 6912925767)) (node (lf 68726792233005) (lf 7305739405685070168100) (lf 68726792233005) (lf 68726792233005)) (lf 3260777))) (node (node (node (lf 5033517067) (lf 878307490654584856) (lf 5033517067) (lf 5033517067)) (node (lf 4362477613) (lf 8265042148516679974936) (lf 4362477613) (lf 4362477613)) (node (lf 1728595) (lf 1130531063107223622) (lf 1728595) (lf 1728595)) (node (lf 17249001705) (lf 9003074054247129382960) (lf 17249001705) (lf 17249001705))) (node (node (lf 86321931657363) (lf 1135002774548742190) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107974297) (lf 864785691555921964) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810635) (lf 6789194530728616263694) (lf 1810635) (lf 1810635)) (node (lf 3482023) (lf 1153051260267364422) (lf 3482023) (lf 3482023))) (node (node (lf 188431) (lf 810731499300257808) (lf 188431) (lf 188431)) (node (lf 516143) (lf 1008906378532192310) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 792716003695263766) (lf 1876069) (lf 1876069)) (lf 3178821)) (node (node (lf 1044936280432230564) (lf 1008911876090232848) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57729796874309) (lf 936833944174329870) (lf 57729796874309) (lf 57729796874309)) (node (lf 140203773452463) (lf 7674737337554715590692) (lf 140203773452463) (lf 140203773452463)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p26150 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x75a839c24b03a941c612380c0a0df41b470c45b1876216c425d83e0a0db19fc70d506b84c202f2834c2b9022d419e02c8ced00b605fc6b850658f921cf2831c239014141862c085ca8c1716f433b85730c15417e12681d4a00b0ebc2c58495079113661dc84092009135e26b850509b141760348faca0b7125c1e44f59876e3d6282cc2d320a9415e2d884c507c10ba62e1805f07d50b9e173833905d13fae0d48feaa0ab06ac38a50538022003409e5051801a04fa38ac5ab00a6075a0a6c1ab01b6053416681d702621cec3f28714a09f01941f442c78cda19bc0a042c3858e0cc4161504d8a5a412e29c854aa093042429a84ae828b140427d838d0d9d05060a280190281129e33784a6a08f037c08845ef8a5a152a2f5c5ef0ac617aa822c6970a4e024c35b85df0452410e40487478fda1d1a820c5a90b9540fe70d86791c2d40f633c8e1aa077080c12c50398bea1bee23282810df521ee0c5819110f540de1db83d8a06b0e2c170503381be04fa816c59b0bdd3d4e12c86991ea5353e0ae81591a9d406e0498ae08e8740b43a141bf835200bc11081be993f037c08b4c999932406c64f80cf1a0140c604080b6a05f02040504e718316292a736ce6f1ce218347365003865a400c400502d900a204a0f1c1af0b8a078a815c6e70aa110f61c3843ca0530a2c811c31d0755154e0c990228aa3154c27d8550a04f206c3b8c32d0efa1dc2812c8150ebb1fec3ae50238316061451f50218326062c0c88a7494b7126452d417b82d205ea363c6c7203f0e1c301501d8322062c0c28a34a03703240618cb2a03305b40b4809e8fdf1ffc3f75017810202e264cc0cb01a2035464c50158d8a1802809c1b1041600a2808c2cf03ad403e1c383a2a01b006c2be47f18e621f943f8500b85260d122e0c1af0b8215f2804c6090fb5401e00f80b88f531fec3d44f4b8d2e3d2a802c03f07ad400e4088768a0030dcc1cb4fff8a3a1a921e3c3af078d3ff63fe87889ff706a40df4ff99592063451b46a78d2e1a9a7fbc05b00f13fd60c389829fe7099c30246a58d2e1a927f8c98b025a26027f7c69706a61a9a317c69f0c5d3fb61d7858507fe0f1a317c62f0a293fae1558587006607027f4c5850802172a7f3c2f51fcb1cdc3fe8760814f037c08940a38836146c21a400f8146003c0534fe387121a7433286dd0d9d1ade1ab85df0d5513de29d86b6887b0824143826c886f10dc27b843c9fc3146427385429fbf1a6c29986490d713f7629385d91e951ade34e86df075b0e24368411b8d361ad435b862d0b3215f208ac1150022046a1d5c3ad065e0eaa7edc04907a51bc600f801901711bbe00586f10ddd021604280a08feb019c3fa4fb59e861f2a7b9c2871ee5001e00380011f691fd61dc84cf0b860fb2369c38f0da50f462ca83d08de7161c0df44a7871a1b32252c4a5094e1452376c7610eca1bb437987f50fbe3f6633185570b953ede00380011f6d3f5e14982e29fab012408b4fd38e5e1d8a7e8c7fd0fb53f3e37987b709e13ec60b48fb09f9b037c0a146d38d3a1b4a7e5c7e50ec93f261db81ad009600a27e3c48d09e13f162cd83d88fe73f042e5470f8ffe1c3a37bc6f70fe53f0e6058c070a293f0639787dc9f7f168c02583d49f7b1f243c24fbb8f6a1cbe3ff872e9f73102c39ac5bb1f5d1be637c8734810f05b40434fb78b0a172c7c583c89f6b13c47c783c89f671f943db4fb18a2a0cdc0be43e787720f9a7d7c3b907d13eb61dc8fac9eab1bfc39147a19eaa1e827d6c5c707d13eae06f813c9e6b14c479a4fa984120a141364fa786d205e23cec79d10221f2a7d2c20904d905e629a81789f47170c7d0c3b907d93e7e1dc85c707d93e560b48f949f3b20443ce47118fca1c423b3c76705f13e6e34d86b69f331ffc3c047ad90221eb237fc6ff0f413e5e40287428f631f543d846fd8dfa1eba3afc7b10faa1d7a7c3c1691f0d3e561af817a9f270a241d24f918f0a1f243994f8f8f021ffc3da4f878a6e3e1a7c6c31d0b9a1a4a366c69d0d993e2e3c087ff0fb93e260b680b89f0f0db40bd4f7185123dc2407c80f0c493e163ac87fb100d3e0e10482689f0315b42b986009eff15842b186009efb1c04405480f901e20443f34f7b8d3217d47bccf3d0bb620247bbc6250fd71bfc3f54f3d86aa3cf27bacf4310011af634c85f50d793dce1ae83a29ee30c6c1d14f3986223ce27b7c1b103660d127b6c20904813d6e34b8f5a9ed71c141cb4f6983860d8c11d4757900a1d5a7b3c3bb077a14527b2c847108600a27b1c48109953d267a486289ec3176c1144f3d8a56176c355480385261fa6104836306891c167a387768df71a5c1ab85db0c4a1f9c3f487050df61e744018f3c9ebf0d940838f329ebb05ec0bb8365022d3d6e29586a89eb3167c1eb4f578e5a18263fe87368c0f181c2b58608817b02f400b80be8ef7206c1cb87038e061dea3a9c7030ea51b0634c86c09ea73d4c3604f558fda205a7a9c8170e9f1fb43a74f5184b21f9c3a5c8110e953d3e06f80289e9b120c2574f4b8c4a1aac7a4c7e91e8f2014401471d90221c727a2c8190e4b1f543924f439022203a7a0c33105c53cfe40788170e0a1bfc40087a11e7b1aac27b844e9e770c3c79cc35b07453cde1b1823c9e6b0da40bd47018e021c620bcc169021205e2799c16902f1) (q (ReplayFast.packedGroup 6 0x1740a681310b8e41e211fc23f06660912132c1ed05a5097e12f8265216a374a169cd711b8a0ba425a8053029a13641f7805f077207e46e986151c2a1c542df83ed1c3212dc169471580a61c540a64717807612d42c283af003e0204655803107930f24802848d20d2385a38ac5c303f24052278c05f1f411366029814d00be07e46e990b71f5d0ba66b88dc500a605341dc84b51bc204c416683ef20aa1cfc39b87730ffa1eec3b08e0f02aa100417b8def007e0ba40ca84ef091a0f4a174c3b905d104c67078d71029a0ee425a8de102aa04c46e281ab0b560b3438a873f0ee61eec3f18fe90b9637bc2bf840909b2123427882e9896e12fc1748e18826307ac098905d029904c603b84b51bc2383c6b8815520b6169c25f82d10dda1fe417a8773053e1c5c85481311a86036401d8117091a13c43db87b90fca1f243ef87f71fb1416e70c814d217e374a82cd08109e140f601a905a9fab16fc7d74fd18b4e402482c45578b9e17920a6c14d1c1e426425a803b0aae15fc2c185851c2e37bc401c4a9206d155e4018d7101be016c25a8dff1c1e0fec2ab814d02921d962d487651fa24102401c4b51bfe383c1fd8557029a05543c49085219a37823d9c59b0ab11e260d585a9076241043ed87fd0e6e1e2485381d68edf0e2c40147198e320cb43ea876e8aaf37140a687b31a863f5402e8149212a155c6b84fd5829a384e8488de098670a7c08b47b3a12e053216fc7730e7d05360a684b51bfe16a41d88e0f07f60b7c0b2815f1bc235c425e83e10f1e1f2439e87b320ae37123d9c14d05be383c6ff815f1ae212f425a83fb0b520ec41f08e1b0f1e1f243f081651bc207ac6e984b507f60e54857908d1c2e19e470c42df85be12d46ff8e0f07f616a41d88e13186635c425e83e10f1e1f2439e84b520b21eca7e2c4fd09a1384e16f84b51bfe383c1fd85a9076237846198d71097a419482b4c339bfe383c25a83fb05be053401d85a900b6037c3b287fd0fb63fa485790611bde385c70983b709523f123b2c1ab07621cdc3c481d707c2170616484b702850b7e6e281ed05bd155e16d8faa85bf37fc707814d1bc20b7c6b884b50b520ec41fd84bd07c21e3c3e487e12082155c85c8e1885bf383c6ff80df05be1e3c3e487e10b8207ac6e945c1896a0fec2d48fe9208242bc83086151bde15fc70b8e131c2a0edc25485cf1faa19142e042df80ba12d41fd85a907620f842d884b71c320b7c0a1414d9bfe383c0a68d430eca1ece70c86811c351d9625a83fb097616c43c487fd0f6613c424c90bc87b314f4369414d9bfe0f646e2814d096a378470783fb20de38646a18077207a385c16190af055e12643ef89d90fca1d943db82f9034a13d21eccdff096a16a46a18e0f07f637847c58def029a07ac03b8dd3072a30cc85684b507f612ec2d8878f0f121f243fe87e10f663f1c861414d9c1e37846a184b50b520f646e290a51ae212f40a650a59c1e12d41fd8de107b237148378e19214a1ff43ed90af207d42960d584b50b520ec439b878903ae42941f045c58b7a173c2be43d99a860f6470c85c503d6405680a8dd29f1700d47f48f8b20b50f6625a83fb097616c43c787890f921ff43f087b309e2125c6f7848d007e0f62860c5b3201340242e5508d8b520b4426286ed05ed30ce6a18c33195605c4067908c8f4f20143d3505b875e161482d42d385a64302866c5831c3219f470b50bb876242ea245c62f0a2a0394245502d847240b2865c0691f3d42e625a90b90b951fe62d387f8a19306ac12a81d4a18f0ebc1e450c58356075a82bc1ab0b56415a861c04507b30edc25a90410afe0f62860c5ab0356075c39f87730ff31f8c3fc8fd8a17f171c80a50bd9c2e1a1c70d50ada15a386285dc4bd07c142e62c1903ea0bf06ac82f50b7896a16fc85ac6151c291ebe27c87af0ff61f02859c5ab20e542c63e68542a15f160c82050ad8b8a405625a861b0c2a384c70d8e150b9e4052855cf8b208142a606d814f026141e61f78fae9c230ee403384cf07d5198e7f282f6896b198c70885bb096a0fbc836c3b900be0fa2331ce1120f237fc7078e111bc207bc6e280570b6a41b470c84bb059e16cc39f87730ff2198a836d06d1c21419e2c5849b0c7d1da64088769065912d683384b484bb09741a25073835641ca853c12507c1429625b82c90281428e2c8907ea14315cc302509f859a41d284ec03b00f112d670884b521170ee42dd840f07d1404633a82e6896b384483c9010896312c427e84b4a02340446ff506f80ae422a808cde11c1e07bc6e2906f0b6a015c25d82cf0b621e3c3e487f70cc7198c3159010a13719d426b509982b2350a84bc1591c1d42560a98e0e81f705c407d5093876e0f5a848c15d1c1d419683283e0a11f14d40bb45638ac61812846c99d13ee0d7c0ba47138666099a2adc7fd0e2515562ad855520af0b340eb4785876e01141ec4559876e01141ea45578ab2155c2aa84c520ae0b443c787850cc5422e2d890650b6706ac2d950898f02125c3ff87b509e9421e2b78571005142161d882d320ae41d4832d0650f1d420e332857ca10312dc1f647d78ffe1f5c2af47858f921fda37bc6f70f09000e0018130a023385c3428e1a8b6716cc808507f8b9e17a283ec5cf0c0941ee0b08fcca0f31a2470d5077841e0d1283ac1ab0b6a) (ReplayFast.packedGroup 6 0x6240ca899d13ee1eee1af8f3280ab32ac6a18ceb0262336c67784bd00aa1ef400081fb0f76282202accab0f7a052409880011a86336c678805519dd35c66ee8d3d1bca09946f14d6f888232a2408c8110fed35b6283854a9ad711047004d67888235ba279cd731ad635b46ba8d670b0a013c3cb405599d6015425e85a907c21e347d9854109e5350e6558131000211040bf8d6e99eb35bc7018ddf1b86382402682cd0b06075a676c4a91eb132ae02f83e687ab017c1ea4c318882380a617cc2f1862145264bd0c50fc71b3c39e43df80b604fa098cc9700b60f7c1ea8131007600e43f18000992f016c1ef83d5026200fc3e3c7c7000129d630f8ce49023002c3bf43df8fda0004098803f00720f7c01d87e287bf016c1ef48058c3e07ac67247ed80b60f9a1efc3e70fda380c1ff8dec8263016c000813107ce0f7c0fe880487bf016c000813110220f9c1ef481180b60f9c0fc880599ce1ffe2208dde8ffb013c85947fb9e820e923fbc42d1fd91fb61fc83f11be51f262cd82d08f8b16a413243df87be0002098c05b000204c40f581ef07ce0f7e3e2844119ca187c67841318f7a04c400087bb00b60f9c3e4844107be33942a08395141640ac4fb47c985da374470083950a8227dc3d98a0a8f7b117400047b38dce0eaa1efc44119dd04c60fd87bd0261053636d85508263016c1f3800100f205240af846500021f8c0988a090f9211041ef8ce319de334c678906f0a82099467c8a0b19d216f42a886db029a3e041648676826300047008e031a8204c43d987e58c3238123f1c7d50fca11046778cd30fc6325a3f2ce01195235043f1c54102e2282c4ce87d98a6205da3e4c7d30f911f5606580d1192d1f4e220843f19e91ef60fd805b07ce1ef400047c999d6110c70347bd8f7a38041fc8e1c8f8f1f1c70083f11be11f1e1fe83f71bd91f166e8861f1c051f0e53a8187147d1f0634283aa8f7f061456c47bd88060fdc70147bb8196035467243d58b760f52059c0b30ddd053602b814c8f731a5c79f448b9ece122a3dbc6971fb91ed60b48f5c8f331a5c7bc47978b5643023c9c35720891e3e1ab8f608f030fec857455580a61552379c057213d06a60d486f28d6f1a5c35b40a388ae028a356c6970d5906f60d481bc837706a40dd41c1835207021e5c3af079507460d581d087c30ec41f041d5835607520e9c1ab03a51b0e34c86c28d7f1a6435f477d8d2e3cf2354c6970d511aae34b86aa8ee7100481e47278efa1c9a38dc77d0e351bd63ea86f48edb1f543e9476b8faa1e62367c7c90d9d1d6e3e4878e8e571f2439547598fda1e5a384c7ed0e111cfe3fd87588ddb201437646eb900a1baa368c8050da11cde40287928e17204438540dd9022037238bc8110eb51c1e3ff870680171ff4005455f8fb2157a27cc7c709f11c563e084f88e1b1f0c27c470b8f7a13e237ac7c509f11bb63df84f8865b1db419646eb8ed60cb206ec70b01b91b4638680dc80171bac00546cf8dea002a365c5730bcd1ae60b4908e8d6b015c83a46b38772413a0dfc589037d1ac61db8fda8d3f0e1c7b943ad8d3a0eb21e8c3b707a118de0b48f3481d305ac07445d58d3e18da109c1b1042513d634e86ca89b31a7436744b58d3a1b42211c3bb084505d60b4817482ef05a40bb417d82d205f20e6c1ad03990f4e1db83d287db1a842ea43eb8d361ad21f4c69b0d650f5e34d86b087ab0ee41f5429d83660a721e4c69b0d710b4e1ac8f5a85a30edc1ea425f8b863842122c3b71f7d05361db83fb20ea075c39f857f0ee60f5c3dd848d09e904c66e18ded0b560992097c05100ae338a05fc33f06760b8a000c0011bfe053402b8dc5025e12d40288ced00b6097c05f4001826200040f68e12800312d412284091bde383c1f78dc50b5606ac0988149025e016c7c58fe91a861f743ed87ff0ffa1e0439b82d11bc20b4c00081d5048e07e46e9824b19da1c5c05d42d19c1e0574098424582620ee4097805b07d216fc7078e1502ba0b446f04131826204bc02d8fad04890b4625a81f90c2a374a122c12f0262016c70784b51b8a16ac1688dc5096a383c122812f02620ee402d83e90ac200fc1ea42d180f200fc01d8def1a8609962008f8a848b37bc2008244826304bc70781311b8a07b46f082d102be037c01d85c704ca12d42048def0b0a0fbc1dc805b0fea0fb470c84b70b4e172c37687df05ea1f9414f87b71f8e045a168ce0f026237142e384b5081237bc1f783b9025e016c6a18497207a1e043ff87b520b104c625a85ab04ca10246f785851c1e0fbc09782450fea3864098803b01be0f2416884b7000e123424a81171c2e0a7c15c8de10dda0bd21e4c4b505d316140eb42d3825e037c01d84b50b0a0ebc1e442d1825e016c8194131896a16ac2048def1c1e0fbc09841d78b5606ac80481d684cb12d42048def1c1e0fbc097805b059201dc3fa8e190b4e3e2c7d58d42848b12d42d5812f02be04c67c58d42825f35c41328de102a20b4c02e8d71026201546ff85c71f5e12d41328de105a635c4098804d19da01546ff85c7077201741f784091c1e37bc2c2812f1c360fb425b8007091a125c24a8d431c2e00ec03b86791c32169c37682f5053e401c08b412f896a35c409880551bfe10246f7858504ca378470783ef05a204bc70c8007092a40fa098c26505a6))) (q (q (ReplayFast.packedGroup 6 0x1e43c18d6519da057c7978db7055a014c0e08f5720ad1e0e0fc8ead03f63ca478f81f11c5203ec7f5872f0fba1ef420182e988ee3c5a04bc09703f63ca204bc0971e3d03ee2d580d983d6391a04bc0970faa333c01887df029203641748d650ee6125c3c1871101f50ba63ef81651d5a07ac1748e468fbf016403c81fb03d63ca472387d5012e16ac667801f0f7a1f743ed8f990e0e1fdc77e840d1e2d025e3ea8ccf03d6391c2d580971e2e1fdc7cc87dd0f79025e3ea8ccf03d607e40f88e29005e161c7238ead00b21f7c20680771dfa015c04b800b0eca36da3efc5870b5601e41748d650fe63faa174c15f1b6e014c16682e8812f161404b47d580b2405a3e9c2651ac91ef60f88e290b0e172a3cbc03d007600e47148d65199e1fdc3c3861f0df23a047f581f91d591e0603a8f171dbe3c7c695861f1d02013c2c285ab03f23ab417482650b960b346b287dd1b6e057c7cc872f01be07c4714877f806e431c0e0848d186504a60bf8db680f7182438386b5003e329a005c5b500ae06ac1d886091ffa1c1c35a83e100f604a400547078b6a015c304907103a916060aa82f6805b160401688050001174e18283a284670d14109c2330ba6084a377c38507491abe37687cc8c170a4c15e420f841e15f22c0c7bd0b01160e2b585e48427020c1094581805a16042c181ef1c051606000861f0b0200b22c1d0cb0059160602e81eb1f3e3742279c5b720f9050e1c68344825f3e0433b40ed80a6415a059c2b9095501568448772809b16fc7d0402d80aa173402a8001005a013203ec52d095900b601681ff00aa000403e80b300de0fbc20480ed19c633a42c28fd119f21a0467d40ed8e0e187c6e785851fa237643408dda80fb00b402a800103fe01f4059ca750c3e11046e8407d80de01dc03a83ef081201f466d8ce319de33a42d5858504ca334c06f907b05920bf40eb8117091a3eda03ec7070c3e37546e785ab009e16147f4826503ae1f6c16486090ffa35a483d8d3a805b0154000802d009b33c42208e0319e201bc69c402d805a07e402a83ef009a338c67380530b56415c166873d0eb6075c1f7858519d2102467790bb19d501360168055000201346e1806f0e0d01360fc807d009a07e46ee858500de0fbc7e88de908823e8c6ef404d8b56013403b83ef20ae0b3430487db01da04740aa8fe901660b9c6fd84bf14c903b61748df08167172c2c185851bf219e46fe407d83f201dc1f784090ffe047416684411c0233d40aa80ed1952031c70689810cf20b9a016c1f900aa00040168cdb19c633c4673807d19d604bc0fc8ce700fa33ac2d583ef19de41bc67c80b302861f6c30481d5048e1f4c30586c519f5050e8378cf90f0233dc33c8cfa81670b240eb87d30b0216f467985cf0cde180203ec5ab00de01dc03a83ef081233bc67482651fd2334c3ef80df1f96050c16482e91f6e123408b829f02ba0bd2016c055000200b46b381f900de0fbc2048fa309e500b602a806f00ee0fbc000807d005a30c40008dc31aea013c00080b302860b2435790c48167013c00080d901be1abc0ea804f035600042208ded1a820ebc2c280350b9602cc3ee46af8c121f6c2208ded0b0a172a016c07d005a01540008c310002370c037807707de000407682c90dde050a076c04f03ae03b42c184411c1240b43578e0c8ddf01d400f9063000211043f240ed809e075c2c084411c0901f601681f900aa01bc03b807507de102403e8dc11bca3774027858501da037c0a182c903ad03b66f285ab1ae101f600080ed00fa057470e407d80fa05746e3407d809e16ac03e8df10b0a0ba416481430b96007c06f87dd0dde35147cc80351fd901f6027815b00fa0ba4164814301be204203ec07d1a7e0b247e640ed800234e4076870788863e842df8dca81db013c0768df10b0a1e5c3fa8e208ddf10ac05082391c3d03b62d5804f01da161417482650f2e0b240a180df0fea352a076c04f019603b203ec1d700fa160c6fc40ed81da37e42c181d70592050c06f8ca51a7d03b603e82cf0fea37ea03ec1d70afe16046fa82390c2637dc6fe85cf0d5e179a016c1f900aa01bc03b80010faa30c43ff802d1ade370c0d5844100fa0ebc6f640978fb6410203ec07d009e35d42208ded00621dfa016c3ef00ee30c403780751ad605746b780c71046207c6e1804f1aea110401680df02860b240eb90c50b061cec7048fcb095230cc17a402d80fa013c6ba84411a8200b404b82c9059e050c70580d90d9e1f842e585831c1a19e47044097805a35d4027807d018e431439c873b0e0e1bbc7e582f501da116404b47d583f201540378077000210243ea4d3988863e842df8e24995b3e643ee8fe88eff1fdc3bf86090016431406c8ca78592050a652c4b11bf212644c447d58faa40cc408c8111a8a057469e481182ae05646f147d58faa04fc40f882301b2037c0728ca7195a34e46528d47009e01f40188810995b329c40f8823006a350c6e38cad1c3a013c6e94d43994e125c4c484ad0a5a15044c64ca7994e37c469f81710a8225e43ec898c900b07bc40247f780621fda3dec441000104c62c590c680ab350c0988cdb0f7a01546558ceb1bde378466d4def82a633ba6f0ca7d097a33ba6e9c07d1021371601f85958b2a0b426e1c4411b8535d62d585b51c0520164028cf09ae7) (ReplayFast.packedGroup 6 0x33ac4028d6994fe064c4c247b98f721b026b3c80b1acb1db42a14d4b816a06026a3c3891a831b741d44d3d80ce3eaa675c1491a7a063c0c1818d0316267450589f70a6218dc6a08a0519d609cc11c8287138e351c50786df0a99351e1bf85310bee1b9c2a78f9b08a628346a2c5d9101f203c3604ceb8316060c4ce818f141618dc0a48d3d0a6202240c689f71a8233ac5078383140a11dc20d85f508b2153c37286c1141a204c29385d90e6e10e26a0c53b0a721ef46a08d430282282450789e90cbe281423b85f508b236a46d3812f8b7a04ba6a1c385060e0e8a6a0ca0f140a0a1c30384770bea02f44e38459016a347a69fc191031a261269ec35d06d234ee7fc8187030629b269cc5d9171534ae34c865f0522036267dc385060e0e9a261c0b50d3217ec227879f0f461bfc3768727102e060426186c299f31e842254cf7883633c267acf9b0bae10e23ffc7ff089d33ce7c282b299e31b043d0844e99df120c2554ced87460cec11e4ceb87121b7c1d44ce78dce339a674c10f1e65339e18983aa99c73dd4354476b8ed6206266dc64b07d5334e3d4849c999f19241f54ca9870e0ea2653c38704d9329629887ba9867197c35f4c318dce204253ac5390a9929961a78521012a207e07b8172902314b42a648058dce408a3ffcf5503011d4e3a987a28f631ec440c47e58b8641b23edc76b10151f4e404875908711e5e18387b28f1b0764133478b8bbe33423c3c6ff08991e0e2988f948eff14c40bd4305870a0c141d3440f82be40ca1eac40f07a9102e2bf82ad08151d960308f4e8e7316d40ea473581c20a72196c2590e9e0cb2388c53b09b101960328fd48263126c09847078dfe1c3237cc0b512f91ace3b48741045118c62b690a083770aac0dd45c18c620a722ddc04507a5058e2c381628b4710e43ac870c8b0316bc82f457f855a15fa0dec5bb037915fe2c681c088173f4c17a41bd88161aca0b1c02f04363fea094c053059a431207ec7a90e29025e01b83f5012e070207dc4fb09a903a609a80e881b70e1c79d40978e5e1f74820407b8a0a152a005cf1f012e3a0406d8efd0b4638a4005802b007e00ec01c8edf1aca333c1f9849704361f7a005cf1f0016036c77e85a301fa3ca403d83ef07e603ea03dcf1f0016036c77e85a301fa3ca4714807b0afe163c76f841505a101ee07e8f291c5201ec38381bd1dbe037c01b8d6509521e1c37c81c105561e3203dc0fd1e5238a404b8e81053e01ec0a4815f02c635947568033072a04a40e044a9892e431a03dc05b00f207bc20b84151c8e3c5c76f80570b6a110401b8d2b038201ec39641bd80b612a439c878b0e0e3b7c01b85810f0e1be40e081bd03de391c02b85b50d6a17041f041bd82be058c0de4707882a1652254c05b1f321cbc2c08edf082a12a403c81c102be00cc6b24581806e431c24684971aca057c08b44a980b6105403c81fd02be06f675682ab1ac903f6714805b012e3a042e485a907f6161c07e85811d5a172c0ff87dd035e3e643978feb1aca057c06f80790efe3b7c1db841300523c5c0de829f055a045c2548f2e837b06f410d8ccf01021e0a07ec0971d0200ac01f803b00723b7c6b28ccf092e086c07e458182c6161c02d807903da391c02b83fb0b52016c2c087651dbe037c3e945a381b63bf40058f1f03ee3ca42d181e71c8d168e01e83fb00b6015c2d18d6502be037c03c87650b02161476f45a3807a16a41328edf0b460b442c0c0970b023a0203dcffd00f612dc1f0458188261f9207ec4010fbd036e00580971d021f6c02d80971d0203f406d8f2883530aac7f581299fa60be207ec05b0e69002e6db800b0e0d03ee2ca8ede8017002c3ea8cce81b718543cb400b9b6e3c7c04b8e81025234ac00580db03ea079c0fb8ead1c8e3ca40299057059a1cec7e583950b01036e0d480590112025c7408e29047e00bc10d89b301f63b7c01f807901b60c8475640db829200fc71480971d02036c6768f2f072a0ab417c8fd30375036e1768e291aca036c15589ad03760b0c398859f0e22424c24680fc8fe700f411f47df8b1e3fec7c890c681f70ff420083f31e2e03ec79447db881e10343f28f288353025c0678e80801704a46958f1f012e3a04067807707de01646db80971d021f6c72387df1d5a07d40fe8e291e5200bc10d81a90e5a002c77e840d0fcb187c78b47df85da055416682e713011f6e04480971d0207b40f38ead1c5208fc0aa821b12f51ef6504812313091e360fe8eac81b3409c3614097812e03623c0cfcf0f19025e04b87811aca07ec0fc81f11e523ab471485ab1fd63f043de409787de025c695804f0f02359478f81fb1e520fec2d58efd00be07e40f88ead1c523fac396860903aa09543cbcfd51e551e0e2208d2a8f0300ec04b8d2b0f0636dc02d815f01be1e0477e805100f20fbc0fd81eb03e23ca47238e290b0e1d923c0c05b012e01e41f78409081e10340f58f290f02391a3c1c0970e0f05fc69542e980be422a07dcfb91df9025e0fd8f2901f63b7c04b84011e3d025e38380fb1dbe07ec79480970f2e0ba2383c0fb1dbe0fbc03a809681f707c471481fb1e52161c07d81f91d5a07ac72380590f060fbc03b84091dfa1ef402b81d70fb60b343838db7003e1d923c1c03f03e238a40fd8f290faa333c017858703f23ab40f58e4700b2)) (q (ReplayFast.packedGroup 6 0x2a8c1ba8ab30a5e1b8479a855115ba114c2fa827f1f5a2b5a559cac915460d2c1ba8adb0bb609fc70d880110123d0c3f58e0b08a618942f88de10bf22b74559905b8a761b6c1c784b4a0b314c47af5057820e413a82ac52f0a761b5c2a7504f86da3cca7d6c5dd101d2eee3b58438977317ec12c4bb58eb21c8a59ec3890dbe3fe2585c52f1f59293e1c49024930b02240ba4793840609dc3c947bf930a210c6b887bf06be2ed4527819316162ee4140831b1ee23f6459e8bbb1efb0dfc10180ad1ea717dc7a94d73863e2b6637183a6949f2ed43df835f1366283429b8ad90dc6293a56cc7bf141614dc6b9810713b23e1c044835f1efa1d047a1831b1ee23f644e38feb15b13df61a78f4f138e3dc61c38f70976b1efc1af86970d460c7c5da8a0b136614742ed83570d56200440487471efa271c1bf827904063d3c3b48225011205d4083847d0bd628144ec846b05423a827becbb5141614744d983570bb61aac4008f43063e1efc1af8387074e1b7470f8ad8976b0c7c3df835f03262c2c2ed8357176a3df459e8387074e1b743dc8bba9efb0a041ab85db06fe080c0568f4f0e821d2c7be4bb581262ed2560c6df06c214bc56083eaa08b0e14812504186ae40fe2ed87b9870602bc23287b8a07b0d843728304a06702b47a782590e961d02816c38706be409618f86e7074d40561c38f5b863e3d6a804c3611f353d661c38f58a00f0e0c7a94f458706197c7a24ffd8a621b7c7ed4ff986b60c441d34fed840602d412c4e479c8e201a7f5c5f71fbb0e0c3604fdb8a7615327ecc3890db20e9a3dcc5f50f713f4608381749f9f1764235880e9f9b17742358f8a9f8f19dc3494fc186fe080c2fc841b016a1d4e12c8753089d3efe1aa8a650c7a1c6c4068f489f6f02d46824fad8dca3e6a7d5c5270d553e7e10186b29f1709e46d34f45825a1b0c51bcf45030126164c286e7146d3de63b4874104493a061ab851d1ad3176c53ec3831d0128de6b4818b031e282a4c2ca3706be210c67d89850316063c4d98a0b13d20c74298878314ea0dec1d583a70112293c504827305120ce41c489c7141e080c2fb865f0d86204c7cb8f4f044e1e3c1a781b5141a276432582be8fff0dfc05a85f9083611643ff4a6186260e9a527c5d70bb617747cd8bb6930b28dc4218d6906be33ec530837b148e14c453a8a7d025a0c741d583a704e60a241c48985149e2a0c05682030bee3de412c4f858cde13627bec5f904b128de51b818b0306267251bca37030a26127bcc1810ea31c943a842a5854a05ca7bbcf7d02e53dce2968a749ec320047a18f5d86fa3782362c333065e0cc40ec82690d8a0b8a7adc35f074d1d263a4870102e53d6614483a89e9f080c13c82289e93177c29386ac9e831b8479fc36d1f353cf62ed8eac9e6b14ec36d854c9e5f149c35b4f2b86da05e2794c4610a853c7e075849e9e2f106c21c4efd8dc2336a76fc59920fd3ab61bb8e0e9d031aac704ce09100137ee0758dfa9c8f1ea425046bf86ee1afa2e9c3850ba51ece18f87b29c3b20643b684570a8533ae1a9863d0d512a061ae8b691ae9247e37183aa908733ac540884314da247c490cb91032627da48fce1d06d2248448f806b1bf138a64008f431c3d389625087a51c43106c3854e1d959206144fb4d39892a132a248c6970d56200440487591a7214b45c58b8d08b2106c3858491086534e635588090eb2200434b8d391c3a2e2a70fc3831bc1387631c845908361c2c21983bf092212ac5c64e1b9c361aaa705ce0b0aa1386e2938ad69c33070c15e4e17872e1dd4704cf431bc137c63248e08884b109424e48438322061c421899c9a7f1bd440548479c222832421c1911c2a34fc1b485311086211c0358df09c2b06440ca8a0a9c270a446fd4705872e1c143554e118dc235ba707c5f5101d382e36d8de115b938261b586e10a5e0faa703c6ab1c0b1f6c2194e038cbe0b5c6f1d0250d7d34e634b8de3100234e43554dff883610ca6fdc63d19e537e62988df09bef14ec36b854c9beb17642194df18c6e3ccc020809901fe00a2679c35319e61aa26f7c8011f3a113a6f4c5311e6537967a186c09bc711fc385841b171537862fa86c095830e2429d83a70cfa1362540ca81158235c456c8dd587121b746ea4ddb9e921a926eac35d1a8b0c7c1d34ad99776064c5074ac195020d746ea8ddb0d3e2b041398ad90dc62da43dfc7bf032606244ce47bf8f7e282a5b4cf870a6e08e47cd4ad995b235145054ad98706064c4e38a0d0bee1b04502881708d617647bb4ac18d3e0eac3718d45138e1a7c1d586e31a8a0d741d18339070617dc36088131e8e2b640c48ac116d228342ec8a0496d30eac3718ad9141a0d741d183390a3a3ffc355863906a6377c4ec4ac18bee1b044098f4715b62b5c28e85d90d563ffc1a986391bba2b0256cc35d07460ce45dc8bb50a4e176435586a506b20d4c31c8ad916d2377e08382c09a8b0e0c0c98b3d177217dc13e8bb508de35126eec1c3057d376e18f8a8099530d741438ca89bb3120c2694dd59502374e3738dcb863e371e14583aa9b8714bc53a4dc18836113a6dbc0630051369e2fb880e9aeb0c7c1d54d718dce35be23b85509ad711bc3db4a8186ba33ac6b58985030a064c51b8a7f0f0614c411c86e7130a29ec2378f9b1502176423b8f189ad7) (ReplayFast.packedGroup 6 0x87c1278431033e305c0e68fd51825093e01f821f08ee09366348afd01a626d20e6c3f31611067e0b4819e837f00fc01e803b0f02186c5f481bf0d0a2fc20dfcbdb17ba2f8c19a8503068214445f782c50966126c1588af48057030419a8343048207343088781187216245f681bf0e663ef401f8bed005605a463a8431154a0f2c01d8071183603cc52441cd81820cd41a1824102d605a40b68fc9008e184463a8bed183610c410f819f82e22a92060c16b02da067c06081ad11c600a40e6824d043e29ea126c34302d20cf45f58c8f049e09a4621824d11ee0254450424f83d2185464641cd866a0d0c12080c102da05ac0d680290ace07340b4833d08522272060c19f066a0d0c120816b067a05b45c687811716030413481af0052093c4658a7b8c222fb2465c43117ad093e3c08169113a2a0c5f540c18f0205b453d80c1191e093c05b8c04818329ec0b680c102d605b45db81af00520edc4654bd7876e184463a478197ae1e045f54bd78436087c61b4bb7976e093c1258c44976f144c28585030a222fe41268fc2971f05b40604b8d866a0d0c1208c55171a2f820cfc335068609040cf8c5517c2238c5c6cc2b044205ac0b68b8b085e10c46278c49076e00a42b48a7f88260b42471cbe118aa0cd41a1824102d605a40b681ad1f9200a4624843111b622cc047884c83ab30f41258bfc833f075419a8343048229fc0b5816d033e087410f8bdd035a00a47c485750ade0d0c19e8ff2833f0cd41a1824103aa067c5c544299e76061c46a419f82d60cd40b4850302da10a4014856f0aea227430085d911ce3e6c36c86d711aa067c4714429866a05a428185710aee226c30085d911ca3e6c36c86d7085223425c5c16b02da236446d802895fb2bf4217842b17c52bf65f3843118d1232e46d80b517fa10c45ec47fd8ad20b42214c19f11bd07560b5816d17d6075401481ad186e086c214473d8d0a1362214cbeb066a0d0c120816911362364048882c83ab0cd41a1824114fe310c5f585f102da0edc1dc8c73190200c42da8057085230dc10d858f1ff607543964429885207dc64641d58c1241cc0ea442998860ee464080570b6a0edc639803117ae0d0c0b4833d07ea161439e8fbd0eb6431c1e387f707c2148421484810dda1e7c22780a90496099c450809511951cf602b85b502da1cf43fe81d583aa41c46024a7f82d605b40d7802914fe2fac57e81e7186d2bf60b4821b11b62274541c091106129fe541821d11b62e2c53f8503043a236c5c583350bb22bf45f84b8b843a0edc19a85030862186c63785d918ee2bf6473868507912a0e1db8a83043e236c2188c2d03d22b7630d8c6e95072f740f48a7f8c362fa253dc16b02da232c46480288f0308745ee45b189761e042d84a6d877a0ee42694a47836206bc13349d99f0e010470a49218a363c5a286c203016209dc1c08f52845b143428384d4844f08b419382269087064c3dfc1891335124629a86e10c922a8a21cc491031a10e453d89d90f7e10e44218491031a177452347bf8f7e10e453f8921092206344218a4704fe116475686db15052766248818d08721efc69d8a7f124214c44218a470aa2114c56e8f3515051ade34b89d889231efc5c587bf108610e453f89211a7614c453686b715462bf45c985df0a4e0d5c2f584911e611ade3df8b8d0872210c57e8a7f12421b845ca83831726149c70486b6971b1efc21c8a7f12421b6c3df843914fe248429d8d3b16b714c42a64aa386da0faa536c7bf087234ec5368a7f124214c45c5863910862bf43258b9306ae3eb47a44a6d8c721efc21c8a6d10862bf469d8a7f124214c45ad834f15462e2c8278b8d176e2e3c53a8f350dc23892827c6390c923cd4712cb93172a38a47a44bb79716106c229834f01ea120426f85210942417c3d58b930eb22eda551c6390f7e10e45368d3b14fe2484298904b171e2a8c5c98e150c9241540758b8d172a2e2c24084df0d3214847124aa38f7e10e453f89211a7614c44218afd16b618e42ed8aa31fdd2e4613c85f71cf928de1c18a3694ff063c0ca8a6c92432e440c68a7e88731efc21c89209e7f14dc79f4e158a6e413a490ce15124138461a582751c21415e2b986548b4316840e64fd18a6e415a7a0c38f04df19b429e84d884d709bc19d826a908f042435c477d86ca3f42249c51b1ace1ada21cc7bf1086211c0c38afd0872145c5c5852f172614b45c685df0d2e02541aa877d1002202440587590e02124c0b94e11840608a2249c41b0e16124c21d4439830e2bf47088529012a106c2ee845908723d043c84e11830e2e2a551c8011e86152c29d8e1f1729211e3df88431546211c70850618dea202c675505f8d2e2e2c7a4841b1a7d3eb64008f419e86387c79a8b949e7b120420d86f49c3712043854e1193ee38442988f35172a2bf482c8b5b069e40fc5c94e0b83b20b9a423c8430f7e2a8c42381910a623cd45074cf58a4210e24eccd3f0d55211e0c888431366211c4ec4a0d823a02a40c04a07821212b2423c453032209fc79e884693b3210c0c889b320b227641ba85310a96154428286e1141a176c6f088131e8e3fbc31c863d2092281a5dbc53106da3e1c370808919e92b76298827f1e7a3ab42eb85dd1e822eda56dc48f0e152b5e2ed827f1d592b2613f85dd156711647564aa39592)))) (q (q (ReplayFast.packedGroup 6 0xaec03b811083a705c40638413190905c60b881d300b230120e9c17102fe016c6134171849e32340b88c7308721004645417183a62fac1278c8d068605ac19a816902da0edc7e48243007e00a47c48c8b02e23f5464083fb1eca22bc04788d682e330140d78c43068605a419e8c8f04e209540b8424f86860cd40b4816d03ee07ec015823d00720272063c0c717d6074e01c9018818f031c602816d00b202e2063c16b02da031c2218441191e32041dc85bf00be074c7d78c73085a01d4424802883a7017c01f82dd08121ff20cfc16903a605a40cf41ed830626920f3c52b06b21aaa0ebc7470ef1075627281231849074e0c381951349073601581cd17c2030c02c8bfa839b033c064805917b100ae0e6802b00ee0cd40b4833d03a60e8c80e41d3839a00ac03b8169063a40720e6c02b00ee01d40b5816902da07340148827030620820e6c02b00ee05a44128183105506fe0b4882b030e21020cfc84313fd00ae23b802a8097067c02583f5080231e20cfcc6318de0fec636404b809631f2069c59b007e29fa066c4bd12b5012e1f98c8880631b8c1d4402b819a06bc0188be7005606fc2e7804b068605ac19a816d03da079c11d824f01a600a42b385e881a70004630833502d20d0401d8c15057a067c1558a9d012226b2018c0cd035e0b74025834302d60cd40b4834102da073406981ef03da079c11d8031077200a401d807500e20af420881d307fe075c608899312f603c44d641d398de126c61a40318c3e31bc61a8c7d085a00c410d858f1ff60fc47c883c6839b033402581ef080d06fe02581d5037e2fa430a8bec837f012c06681d503ce07340e981bf05be058a0dfc04b019a06bc16e81d5066a0d0c0f3823b039a06fc0e9c1af02d605b41dc85c7005201d47d741cd990e185464141bf83a606fc0e68c6285bf086c21f8c38849f2f9c10d800083af0f2c5f141d583de03320b2c189127103367c480cc82c7144c28585030a222f9410d8c2e819b0cd41a182df0476075c025802b067a099c0668165176e13cc127821b0852058c3998fbd08aa1fdc0ea445581a620b416e44299806092c620424f9852092c5fb4165819a0cf41a18267066a0b7c11d816902ca05c6464889f012a23d20b2c1d700960334069833d0686099c0b8816b02da0b740b2824f00510b760b5816d076e00fc01440cd867a0d0c133817103ae012c5f28bdf17b2033412582dc87a31b541f542dd877205ac0b6824f106600a2127c9c908aa01d44e3417183ae3e240b883431f120f4419a82df0476075c025824f05ba10a424dc21b037d093e19e834304ce034c0b5816d007e093c0148577106618145db442988822fda208ca05133a02544d944078c3e2fa21e8c33506860b7c11d802b0ace15d42f443cb843630b216fc1d7009600ac1a1816b067a05b40d68fc9007a093c01481651f12099c0b882df20fa2eda16fc8f7085a0b762208bfc82e311045ec416587720cd40b4833d17ca318c21688b302e2060c0c38c13110a249c0b283a283af2f9c02580cf03ad0b6e1fa843883af3e2461f8be700960d0c0b58335067a05b41338bff049620d44198029007a08ec000821b1355074e5f2843f17d9073621f8c74829f19041f5411f8c821752062c0c504f609e44d840c5935609fc4e240c186020b02046c0951355011e0b58169008e044a025c0c100960234059c1ad035e07fa046cc51009602cc6238335067a0e8c04640b38182314c628802b087210040e68410811b05740b5816d00ee023403a8028811b05a4437818710fd012e1908c510182314c015816b011a04fc09e82c905b60b7461d8c590166101c02583cb018902ce288850b09a20ee462c85ab096e05ac0b68411005206b4615858703ae1fe402782df17f641c40e9408d98a205ac0b68c1f07a202cc1db808d005206bc61d40b382d6140c288816d189202cc60784ad092e053c4458887005102ce0b581690a06144408980b30221023660f80530182314c2d5802b18a20f442088be1068605ac19a816902da0edc7e48029047630ac0178587011a047c20487891895047e438886b011e2082046c053035605a4440881d115e235c046811f0242325a208c3ef08021f2462443d198a2030462981ed18760f44203c40103990f462d5804b0b960f2e3ee8f99007e00ec6248773181d0b162b585e8809716142c38c49009630aa062c5a70b9503060b6816b01820b140148575005616441a1833503ee0312162c02b035a0cd41a1823b0aee16442f4424f82d605b4843424d8cca1cf42ea424188922fea10fc56b0bd90306015859106860cd406085cf007a031611d85e8818331440608c4917c20d0c19a85030a2200f401d823b181e12b424b81ef18ae0d0c0b4833d187609a45c78bfb04aa2bb455b808f139503060158343066a012c11d80c10b2210442038c4f189610fc83f8c5681830124281851107a217ac32484ae8057030401580c5039b00fc62440c580562f8462a80c1018a088401e8c2a818b00ac5f08c550862030419a8343048205a4552803b02e2303a015c0c1066a0d0c120802b17d600f43c080c4837f034c21689b4818b03147c48c04818b00ec60c8169018a05c44c9402b81820cd41a18241005606fc10f803f00760734127824d082e2b72127c21f086226d40cf80c51f122fca0e6c03b037e) (q (ReplayFast.packedGroup 6 0x30ae1c6866f0dba1362133c1cf0152099a614c3790bee34aa01ec03d0b41088e19582a10445309e1be85db05022fca612c37d1c05307e14483aa983b1dc440686a684b7096c05f4c1b8cae1a4a321c64d0c8609b2088c03b022130661c382870749305e1b38cda8087010c02082bc971b0d9c5c683a695b30d9c1898ad8982b0e1c39e47fd86ee3782136c5fd0ff9018e136826900c6405a609c017001a0282608c023002a0272607c3670ca614cc1e44c05886e1f6c7974597814205f22c9c5970b260b0a601c4730c512ffe141828116052ff62ed8be297f7238c5cd4bf9836206bc13446238fd6188a5fbd0430d4d291e05c8a468457410c11546458526193c32281de97eb1a8483b4bf38bea11944074bf19e863f721e8c3670c960f425f6cbed155602445884b8d971a126a5f7c64b0daa126a5f6c08f20352fae0e782e097d317dc6484bdf8ca214d45ef4a7b8c7229ea5f3c38d1f092f9631c86948ea70e0405885fb08b6106c3a94be386ae08a482186ac8b132f542c48bc697c303ac70a4bdf821e3d325eec6390d5a148c3288b4497b7024c2ef82268def1bdc19c8ff897b300ec0894bd7839e0b8a5dcc3811bc92ede030813c8f030e045dc458986ae16248218780971f0de41c08b8891af026411c88d700512e3615c8e1497170824142823c96d311bc55bc27d090f0e046d341c986c6072455b4265890e199c322826496170f047604b0986c6043404d8174859720047a185b681b30b2c06c4251807201e206cc379059e094406c4afd87120e9a57ac28b1e75172e1f785ca83c707fc02e81e2913b0e3c44e4add892a3a4255bc09b04752a8e26f8f629507195c35e410b8ca2042c161489d8bfe17f444e41458daa19bc0a283ea94ff3d9c08d4a7b836a0afa536c4fd09a529260ec82e287c704e41f184d6933b0f0421b48a1836622824adc5db04060892490c0ad1575072e0e5864f058523de24190488fd305ac14a87e891eb390c6d582cd1d45238e79787f98fb61fe246bc05d03fd232e818800d205d22f6081810d00511fe629385df0ff1222e01180b89087022470845638ac2158a2eac7df1622210c44542978a461ab2132c2970ba900d61328034915f176c58843d98cda0f62450c295005122761b187e91ede0a5c2be488b977a3cbc58948879e66221c0bd420f9ede083c1a2488780820282442c17b1e6601048174341868215f401180ba91030e3c7d244f189e21062437c47908ca39ca421c5230bb61aaa40ecf4710070d343ef47fd8bfe15f23fcc0930fef116c78b47818bbe1e022c3c3650b0d1f7e2ec8faa8f7b042c258478d8b9a1a520efc57d0f12077c17147898cd219cc2be4781812608a23bcc3651e651dce1c08f8a812f163c04b405588020152060c651018107360c581cc8e7b0d846b947398906281a399c45712411bde1b28dde8c0b0dac5b441bb86c63772019c0330375171601b87de8b83013c83941db850a076a2dbc37d18650d0e1b38342833f14fc0cf45ab80ae1ce22d3c52319d504c61b08fd8806b00d4098440f80b6103a2c4c3571e91161e29a8ce889e714bc6fb44b39ed63fba15bc35f02f1090615b824083ab167c0ea44a986c22c2a24dc5371545105620a8dc4875b0e241d685c509b1076e1c785ff03b63e0a22ac4611c1d110e0bd89d901410306149810f018111060ec9034887f14ec1c684d888530da46fc441189b63d8a203c38b0f190f2e1bb85f704f6203a1a1c64b07d10cfe19f8331038608f219ec26904da02046db43358cda1a3a15dc06303c509363359082848303842e041d58092200a0e6c183031e26920b1c061028d034e0c38b9a80570f2c06990190055034e03780470686142c19e8511080e00ac0e6805f00ba016402d826709a6058c0ea824118a6312c60f8c5101a612f45044241880e00ac0e6833d00ba0d0c02c826703aa058c02f850b0a22016c26980470852034c120806b0f79090660e824b17e9034e02580d305760fe42018c7883ab017c285851100b6134c4e389cd00d607544be4163880e00ac02f850b0a22016c2698047049a09040fb81628483017c12041638056017c02c833d00ba0d0c13381cd176e0cd44e389cd07ba058a16fc58f05bd101e1e59018849f051c0b341bf849e06fa1e5c00d007200aa16fc03705bd0aee15d8c4e866b07341a18335135607dc11d43c7806e163c7fd42419896315c02c824086830074806424d803600742c885cf0b6e15f4300850b067a0d04288824c85bf0f1c7c88ffa85bb062451a40f385ba25fc079899685bb03dc07a8978857730fc1258bfe84cb1bdc833416582ca061c0ca88bc82cb0594456424f82d206140c888ac833f064c0cf424382d2215c0e9c185117105c61fd843882db40747fa8978819b0fe421c40c787e610e2023c171018e32142068c81082e32340e98c73008e30dc2c783ef215605c40638c85081a320420b8c8d1916074c6398047186e163c01b83ef02d605a486384a9091a306401d8119053e025a023c03d02e2031c6428047082e3232023c1ad03a631cc0b880c7190a05ac28585030a2205b42068c8b1902090c64984ab092a093c023806d02be00a46138a6d0199093e0638c8502e2322c0e98c73081a32042d4824e848705c40638c85081a32042d48c8b03a631cc121824f84ca3062121c16b02d2) (ReplayFast.packedGroup 6 0x1d143a9816320420aec40f81b5050a0b942cb88af08ca11e42f58f188b2f19ac332838f0d3a2fbc0b4836d0a6e126c323820f06a2090400f80110b2d058e3a9874502c6408415dc32118dd058e05781b50cda40841908077087211f449084731a460aec47a80bb02c524860c88b7c90df02ec5db481f832224e23a9c1b5094e41ac057846508f2348a3a2c2e5036a0d7c1c48c548def026c082817485cb2ee417281b507120d7458d83a687d3178c32383e885cb2ee417281b507121cf42a942e585ca2ee22c4cae703362eba1a8c63305390b962a981b507123fe467982e5030a2b9a172ca670aa60c6c1d5828919b6080c0da8389074e0cc413983530d2e09bc0c2892115c60dfc1728d3b052204b4375871f03010b961bf866f17ae0b9408e818084af32bc15682ab1eee32120dac1b50b120d4412b86050dee207c5d846f786a216240da825703162a0454b4257836a1bdc0da8b1d0b120d44140818b152e3f445b9834f1f0e022470a80eb1e7e175c24d863906da0c145c4829119123dc45a882031e9e02b43a087450e3a1d2c39f818104ae0b341594589836a162437bc191176116262c48dcb0ea516261a881b517aa2c7414087530dee1624101901516a11bde18f82b7179618e431e86f716e51d4e0da818b152d0d460da81c7830a2ba20dac1b506a21d4c0e38605103f0a0c43743e58162321a0e3c1b50ea63cfc2eb835106ee071c5ff8bf286a329740da87531e7e3e1c24d8e1506a2071c5be8099126a24e44ec881f01fe00a42f085990a6e053c2be85f5015e315c09c83e496230e441a243e587ca19c426b435194ba1d4c0da8f870132071c49a893913b2385440f80ff00523cfc2f0849b0b3214dc0f0c137061a053c3c4857d03c20b9a196c351065929760e381b50ea63e1c24d8f3f0b32276481785e90b9e17d45cd846f1859207e0e390208ea7071c5dc432d8a4a207a0e3ca5d1b9606d452e8c1514ba0c7c0da836114ba0c140e38fd11e7e175c7c38089171e0eac1398bed198e2c4419682030ea62daa588c5f713b2126c79f85991f0e02b481785e91622173c2378c1c998f06d40e3849b1e7e3e1c4ec8599168240bc2f4846f0b9e17d4616c0af183b11e468f432d8d3217dc1964bed95ee2cb45aa85f704060d3c81941c7836a297460a836114ce30741828d3b06fa1a6466d85f704fa080c1968cf306223fe419c8a67183a30b432582bf0f1a071c21c847d17da003c2f484730b9e331a196c20305220d3c19680c30d6530b6533834317da333c6794c1d830a30b2533c185155529760da831d06c21a641d583a704e60dbc1c28387183a154c533849b1e7e18147c385d71ce20224695864b14b934ae1018ccf869e309e14886b2836b06440da8c0397362f761c186c388de02bc3614bb983220614568477b8ef616da361c5f519ed09662ed8bf2836b09640da831f199d06d612c81b519520c7c60e82270d852c6e18f85528d87062c54445d58bea35aa12ccdc70369089e2ec8b68836b309c18f83ab04e606d458d818507062b9c1af83a7070e2d3c2fb8203015a09643a788170d86195c63741b5875609cc61381b5030a0e0c555835f056e0e9c1c38aef0bee02b47f58813102e3d1c3a78259064e17520dacc27180606d41c38ff9074e0d7c67941b58bb60d5c1d582731a560d7c1d3833917722c9c083877d0dee0af40448bdd036a089a69dc185158d300e2ed8357075609cc61382891a560adc5dc8b450b4e20044048f430fd61af432b8f8d0d26300c21c4d2b86ae2ee466d4cf3830a2b0a113d043044d33ae4098fea99b7061455d4c29840630a2613ce71199e336c1838a671ce2309c6674ce9825a309252ec18b14b9336e1ab855306be0e9c1d5838704e62ee460e4ccf83162a5260ec18b14a9299e0c58a66977317dc2ed8bb90e821f9c7a780d10c4908661a78219055a0a8460e4c9781123e1a649c675027d08161b08c48811708140458228991f08e414647758eea32367a187fc99170d343554c8986f60e0c5c446eb84060d3c3754c878bf6311a642c3530d5911061858440990738544ec81169807172460142a79e8e1a9c7cb86eb054e0892640c20306ae1a5c7cb86eb0542256a5ebc71f0e461bac3a7828f17ae095a62ac31d074d22be4578bc50bba2c6a457c5d9115d053e1b5814e948f008400d8a4684770a141c7820903b2101c62a866f061630f417381b300c2222c142838f04120764203830b187a0b9c198829b00c209b480b81c5838a08ea63ec46508f639ca63bc28304fa2cda63ac23b0b9e16742f24c738042006c05b4beb86560a3c5f582568177007c00c80ba98df07ec34942d785e20b5a636c6dd19f531a67b78345047a009c31981c50af918d631a84890539318614d82e298b30a0c5b14c579e8a2ea262ac28503b20e2c7c14c53895a12bc32682d098a315c42bb8600804f15e4013829c989f007c04f40f58c7a148c07a8cf2923f0a2c18e891e97cb17dc7a242d397ca0b4a625c3530fbd31262998cce988f106c22d844e988b17d42fc8b50988700e404f4c41824a309214cc29905c91f8e1d887e2987f11942254c3d86160b8a61dc3ef08f500f601e81fe987319243474c379fba30d62f88270874b0c0c1d24c338c920f5a617cf431fd530b62ee8ae0971f2e3c596837d16a11f8e02b87e30b55))) (q (q (ReplayFast.packedGroup 6 0x12c0fd802a8aff0ee42bf8e3903de3bc41db873b1d6d1bce23e86271add15fe1dc83b71d6e1f0c70080370de63b941ff8ef103f607f47318e95072a3bdc00186851dea3bcc16782ad0afe3f4c17947c7803a222a3e1c3b9076e3adc0fb8ef10e770ffc77286f387de1bca396c6a107551bce1dc8c7b18f23bdc350c62708f51a0e73583f11cb10fe61dc83b70f8d0fd61fc8ec107ea3c0a1fcc3f907e23b3a085c3b7127221fc27084e7126624b439c810a8cf7189c75f463f90c2176c418462b8a5e1792313c3bb077a15142a385148b8b3d5c2bf412987720edc75a84011dce0f6c34280031dd63bb4156862b025117063ac84328b1b1a7429d8f66858b39d42628d7e8383158416241298b1a00dc0e081288b731e140ea817c8b6b0d5c2ed851d0d550bd629782f48b63102465545ab995a4012003c4bb000e16c22c5c193131d16063138bf10fcd157643085d91099154e350869b0bc907b62a981cd03da26322adc743204226340c689fe835706ac3f145558f7e2ee44ff818713490b7616e87c3031a060c5684415817a021a205c6390bae1a921eacf57078d0bd61b08c46837b17742ed8a1682ab0d7c0ba4129892a162c31f40658d3a227202cc3670a5e3bf2001c5c50cf619fc1f78415000607dc0fd81ef1c6e392c7228dcd1c5e331c01b82ad0afe097c3988d791f96055465c40038cfe19ec34185c5082a000c032812903f6000c7668e5f00b2345c125815d1dc607dc6fe82ad037a33cc75f41bd8b5633bc39d40599dc60fbc0de8ebf03ee016456e82ad05ea0f5403c840b0d6a0b346cd440b9cbe3b8c1d5815f072a12c41618d5d09322d7a1eacee3007601c425882c314b6357217ac14902b601e401d8d5c825319fc20a83ef0252097c23b83da82530bd40fb812885eb19fc33d85c5082a1a0c001806507e63c046798f1a825319fc33d85c5082a1a0c001806507e6125417a8add1b420ab409442f587de16e4836406587de3b5c7928f0d03ee07ec7118e77006e15fc396860900ca097c77b85b50b56170412380bd1a5101962bf872d0c1236c437982cd00a63bdc20581d1037a092c670400387de114c1ed81f703f607bc1ea825f096e0bd40018ed71e4a388c73b8db1006e0b34029857f0e5a18242c081d11e46092c0328d2880070ff47718dfd0aba366c3b082cd00a605542ad800308150bd671b83fd1c8904a60aa82cd05ea1d8409486090aa904a63b187610fde18240944ce19a5205546704cef9f9632e61ca82f88d6b3f9c35a43db87b63bbc75f83fd1ded316673b8e6907e6397a1edc3db1dae0fc478643db87b60fdc6904add98b2388a2e2c4150cfe1a0c2e281fb1ca51716677867f0cf61a0c7548add1d2207dc6f585c5042a087410d8eaf197217ac24d800e99df1a0c33f8e911d5216e41f78cee9a573a6c1f98e909a473a4c1f98e8a9a433b341f98eee8fe33b841f98efe8abb3a447718dfd1b3638dc0aa82cd055a0bd2094c63f0aba04a20e0c7f1038133ce02f8fb895bb2b747594cef87e641b474d4cc79c760fcc71b4c89874e33ec1c48676990f14e46ec4c7d8a0a152263bcf051e2a12547624a0588e211d45024c6f89ce10e2634c52d19dd316670683f31bf912ce1a4827f0bb612ca62bc6e10935311e37283ea98830a446204c338dc6402257ec7bf0a3e14644d08afd040b1b8c1024c2d871e1b3260ac6990406409c7f54bff8b4e18f47234bf987060602503c535140d0fa61b583e88c670dec31940c186ca030219ecbf906791ade1a686b689870e0c2614bed8276426a085c53f02c9040618c810a81d304040744bd78b3e40da5dfcf2f1361084610883ec976f0ce419782be8227007c00880a081c7038c0894a97835a2a5a5c7c53707912c6e1ad900e95fb147428f89a6839b14fc0e64a97836208f2533c51b0a322e5a074c48901d1297628d85191421292e10e821b1989291e29b8f870102110a086c10d07a524861be8de305b123d647a8a7109c62e8247ac4e909b629ca0e6c553039a06244bc48bd831e2642086c365021a01140ba48a186ca228416082bf035a22f22f6c5690aee17b2074c29501d1087e2b0821e91af147428d8a16910306540c48aca85bb06540c782dc8f0b166c3c241438d3a0a4c0a147bf832606543df481f81222a823a2c51d0a3614645df47438a7e40840c7819513051b261a5834d137918ce09681808c473d3c3a18fea8a6714cc61944238c46205a1d2c49b1dbe3cfa1a8c5990bd10cfe0c18a4a85cb3fac11dcf750fbd07767ba86aa83b717e468241c98b3206d682b85e482c70a4437540e7826e077417340638b221664346402785ca05a40da869d02c609cc3a28c7717fe0e3c523836904120d1401387e903863da40e4833f2042207c0318315113a164446b4027836a058c3a28c77071e0b9411d802709b21b3429e85f105062df40578ba906f604b40c087230dfe311c5cd40278d3a31dc1c7816917fe0da41048345004e31640ed8273148e18cc1a8801f01ce1bc4440846508f21b242fe826d18d2108c2cc85e30a2a14d40c880af175e2e8c31e8d208477058c13982e5036a0e341d28c7704762ffa1d2c35f07491d4e084817c8e7314d439c459786be2bf21a0cc7306810aee18581d9017e101a030c061027d058e0da82e502c60aec810807718f90aee1af8d4682c7) (ReplayFast.packedGroup 6 0x62c42d43f586da05f217dc2fb0ddd0be61ad82f887e71f7c2ec88090eb210da1edc64b077b0d9c1604033806601dc4a443bb86a63dac2d343959d9a10c466442f985260bec16042e1870a0b8217bc45709250bce0e182c2858b20ac2cb886883fb3ed42a141bf8c062fa20d4c41b08b6130a076c04b0b9a03b2085c53909a103b60198439021615d42b383b9002a0edc0118419035217940df81fd124e24fc2ec8047058a1a742c686270a62027c07688ac858b011c2ba856f0c0225142fa8f2d1922189a0fec5750ace17940c881bf90822134430855d069a1f7c02388011e861ff4434858d0a621a0a0d4c4f3021606a44348191128906a62fa8575076e0ee420c856f09e61804297869b021600741dd83bd004606fc28a86270a7202e469781a9015e21020d4c6831c2a103c0bf8dba82171b9c0d4852f0a62042c0fe801d004602e4162818511850b1600a8023013e030c2ec8185116507f637385510352042c298852f063a0eac13984530772007401180b9109a218441581fd06b23bfc3db84491a5906a618e86e7075609cc2a884530a9a14ec0d48869070617d440781fd8bae12a42ae41a98dce153418e853b0a7215bc2bc81a906c20e9c1c28fc683531b9c2a6853b063a0eac139855103fa25dc0d4821d87062fca0fec5750ace179401186e70a9a007418e80b90a7215bc00a85790d2632241ae80a103a2030e66880c31a5906a62298955035215720e8c5d90bb6236a0d4c5d912ee04a620d85f5070602bc67840ed8122334202bc2c51cc5014e29c84d2809710e4019c01d002a0fbc03c80ed00a600cc0fd87b2806703b41db83b90096015c1fa803307e60fec638862700a60074011831b1b961a8414481290a723d9c05b852f0a62042c6888c111db232fc061863e82530fd401983f3076e0fec02b80ed00a631c41dc804b06361a840f88df30c4e16cc6e5856f0af204a426e84bb097a3b6c6cc815f0b8a356c1558c8906b62412094c3f501da0edc1dc804b00ae00cc1f983fb18e2189c029856f0af2215446e869319120d7c60888b7011e32fa076cc3b00ad014e1ca83f500a600cc1ca8129072a0ee4076805707ea0edc0d485470a5e24fc49385d90fe106a61de83b9072a00cc0d484d107ea0fec1f983b703a2000c02541d187760edc1de8515000631c2076c3f500660fec1f9839507720eec1db83bd01da042c0d481d112661344001804b18e214520e8c3dd006506a629c812987ba24ca085c5750ace18aa076c39507ea014e49c84eb021500ce1f780570066175c39d8552806700cc07683ef00ae07ec00e801500f21ecc23d403381da07ec019812903ee0e541dc88d500a60e54140884080a739946e88221196100ce07681fd03f6014c019835d19d900ce00a80ed07de07ec029823f003a01e41ed803280a707dc076403380ae03b40fe83b9076e3a240fd8e5518c60e541f7801d002a01e40f781f7029237b40298d9702be355c15582f90ec61cbc019821d0aa63aea029c3b9076e38c4166805305ee1d8430481d104961f1c68640ed872a0fd41f783b9003a00541db82f31d7201e40a4867b03f207c40f585b31bda38c40d48d5702be365c07682cd0cc519ee33d82f307720edc00a83ef003a015c025807918ce0c6c39646a18c4e0eaa33dc39500ae0edc1dc804b05e6319c350867b12711a861ca8841002a0fbc00e807907ea0edc27084e7126624b439c819d115915fe1888b1a87f302bc41a43db872a00541db83bd0046249c04f83c1140e24b2179c3b907ea100463f83b70096015c1f786f28253005401180a080af0fd41dc80570afe0fcc20083fd1dcd015e1fa805707e60ff40fb83f903fa0edc1dc81291a45015e02b839507ea07ec1db83b91caa3ad42a080d5108240ac42d405787b60edc1fa83f707721a2469183950d0a07dc0f7867f1d920fe47198ecb055a015c17943958f860fd43f383f70fc61a842bf83b707721a2469181fb072a395a350c7c3076e0ee4350804b0fc60fd43f383fb18e2189c61d46a1802a0fbc00e807902921f9c3f187c307260edc0fd81fd03ee07bc342867f037e1ad462e86a08d6b0e547168dcf1cb6397416782ad0d691f9e1f787c30fc60edc1dc8c6318ce1a841db87e307721f0c1fa857f03f6395434483951d111f8e3f183f507fa10041f987c307de0ee41db81fb009631fc3508ee68fc70fd41f9840107fa0e4c1dc81bf0fc61f9c77381fd1d251f9e00a83ef003a01e41fa83f30f861f9c19085b28fcf0fbc1dc81fd18be1a823f1c3930f860fd41f983fd037e0fbc1dc87e3072a313435047e3872a39823e1c3f50f8607f41db87e28f870fd41dc83b70f860e5462c81fb0fc71f8c1f983fb1db91f8e1dc83b71d7e100477d47c387720edc6954683830e064441545c5876e0ef403e45b3876e16cc1f983fb1d1d16ce1dc83b71d2e100474443db87720edc1ed457f87720edc2bf8eb908063ad22bfc3fb07ee3b0a1fac57f076e1f0c1fa81ef0b8a38d402b81fd0fc607dc1fc83b90d060f6c1db86850cfe3b4c76a82ad05e716cc1678fe505e51a0e1db857f0f860fd40fe87e303f60e5434145c5876e15fc3e183f503fa1f8c0fb83f903de0ee41f880371c7a015c1ed80030d0a3c2c2e28f088fc73a341f88e9c8b8b17142d947c387de11da2a9c5670aa61bca39dc3b9076e)) (q (ReplayFast.packedGroup 6 0x1a641488203069e1c64532419d8c721b8c24d81891aea063c435402b863a00ac19b83a281a30c3c059402b836206cc0688361068a140c377802a81a30c741d1835f01a20eac44d86e711be067441640d1874603441af83ab0bb622fc373818912d5086e2ed891881a300ac7b7835b06be03441a3831d002600841d5809d104e21740f3880b0e0214ac41688370aee15a40d781b3035a02cc2f3868504361124156867f1b9230f400582cf1075086e6f38e51043632da224ce7f1c4e0aac22440d59aa2358c1568d4881a300ac7b7835f0026008404e835b013e03542f68cb501a239bc243831d0165121e20b847c81ab00ac7b7835b06be027c0098021013a15dc2b485e701aa033c23c8cc485c30bbc1488c24813f027c24385690af6046417086550dce004c00d831d0f1a01e2170c4870dce027c2b8857b0a5a3dcc79a8789063a3e3417086768f13027c009801b00f1121e31f818d090e20f231fc487013e2082243c87b013f027c0c8863e84af15dc2b483690bca2a5a04fc1190f12240c190863f106a24ec2bb8569035a1794491846f0bb2027c29883691e6a2e2c54b894111e209cc243409f927622a429583530aee15a400981ad00421794491809f0122095c65b4835823224ec48183530c7e23442ed882b0a623cd43dc89408f130c8431f81190ae215a42bd86e70f66372c0fd86950d2619543c482b71ee614ec64483470eea061445f87b911891dd60c288bf0bb6226a31fc1190c7e21742b4857b107a1b9c18f87b32056372c14481fb08a620b441986950bb61e2429d877310c918fe08c885d069a061c31f877510ca20dc177883b106a204c7a388418fbe212241ac1af03661af47f5865710660e2c61e47758db610fc31788a305de229231fc375069a0e4c08c85770ad206b441585311e6a21943ba839704fe09ec416883306d218fa3dec52d1e690b860d7801b004a06cc1c287bd035e06cc17042d78cbe0b5a221c30b0b9a1a42135c52d0a910466370852f004204641b68491106a3cd42a88453088618146ba826b109e0644494426b86da14bc3708a751e7e175c0d7801b004202e42218c510c0a09ac6ba8841032221941e58832908320f44978941124620944784835823212440128c828233046441a8183030a208241ac8270232062c4354119823240f441541198dc214bc53a8f35064204621eec3dd087104662b88013003600942bd81470cee059c61c8118905720ac418c1870322209a415c8a9030a20f2412c52103511fc609d90108fdf14843f3c41b0b451f9640c8de08fc71b846e147d398a209c23e8c1690d360db47b747c78026008405047c38bb6242a3decc9305c50b5e14882d68f3b11646e044eb83b23f5a0dec1bd136a17644de4245802e003404f410189d6091408042ff85260bfc1604789986219523b2c6970a461bb2228c3dd08a109d613a90008ec71b6c31747618a721b842a6473b89023882212c4250e151cbe1c382891e7515d62ba85a687730c741dc46a1803e0064350472d8632059a26cc53b0dbe0e2426c46f38bae3f7a1a8c5371e7e126c1b583508ddf175c619411b8a7614bc26c811b096918be2988fda80e714ec303406d804e215a020c07300da00a2003c0810082001a1b5c36b029e0fa47cd85e10af9046e2de8f9b0b9e046a21fc66f087d12962e785bf0af90f2631784a50ca900c61b08030808b01143c290370b3e0f22003c0070ec91a8600388a083c3001c0f04645800e1912136c00704d9190e003864280cb001c032420f800e083a19ec00706790936003824c8853001c21441df800e077a341c0070f110eb600383ac8cf7001c809411b800e046a2bec0070af900a600380288ba714f433684f48b2f148c5ff458f807e0f4a2bacc2f100110f63f284d2867f100421c41fd83fa0cfc55543ff87fe10e2217c0af135510b62fc85f5169910ae008905087f30fe42168cc1085632f2216c42f08623b021fccf05199610b476840d39102034c57041fd8312063c517404b820e3862003c04b000d059678f8e1481db1ea43ca403388e207f47f540238a7613d2003c00701da165c019401d8dc635d2003c575000e03b40198165003a008c23080b9087a20d41fc85f9183915d607681930065159e1ae8f7087730a24313400781da11e400343b78d0a12aa1cac4db03f907461c08c14809701dc025401586be174a003c04b076e0ee420c85750ace17a434183ef07720edc0fb8001002a07443508ee91d8a3c1434486850cfe163c7508c770016057400340158d0607dc00085750ace17a43718014814b088410d8e6e802b00541db80231e7e3c6405283950cf6332235ac3871f251a862ba85670bd2074478c468381da1184019467b8442236a1fcc0b507f10bee1ad82fa8cc70d5c0eec1dd1fb907460e888e70bba255231fc5e51715180619187de8adf0c8c35541658aea15bc0b286008c571b8c67d462786be0e8a0b2c0ed02ca00ca304c5d91e0917161858e0a8b2f063c0ca887e82cb05940c9818f104905960ca8165058a064c42042c58712165a0b2c6bb0a7e1a0c0b286dd058916ce2358a048b2f1b747ad42c583260624420831f058916363ac87d08af30224399455d8f3a150a2a9c45908361f4a28ac64b0dc6126a275c6510f79130e22c8f168893086c0b943fb9eea3f72019c0331122) (ReplayFast.packedGroup 6 0x10dc0448783116a21b43198305114d0e764a9894d109618cc09181911226220c81e89248737217c102885085770d6c805425b83b20c2c1c582bb04b609c20a2c3670c960512118c23101410e6614983bc872f0ecc1da86ec86d7279c0c98b7c814b292c0524351850a101a1a0c36d148d0b3e25f84bb1b0d0ace1b4817a80471b6c01140139b0e364c25d8d8a800f004c003404180260102156c013094909de009836a84db004c1a8411b8026046a12bc013090d0936009826c8487004c32141df8026140a0e9c013049906ce00981de8363004c34141af80260eb20cec01308510366009857c8053004c014409f93f200960c3899e802703640098025035d004e06c80250026095c377809f033906be43d883d031a20820b1c53120950096009825700490366415831d1056004c1d586e703a61c6442b40c38bb6118428e8f4a813b02d4036c2030f01011e2ed8f4a804314746b385a68027004c03680d90042064c4b5402180260364036818b030a224c15988be8027004c41580d90026067404f905910f5006e1c782ac802701b400d835d06be0e7c06c82890ad215dc2f38013004202742b8857b06821dd4061401b82c609dc03685690aee0a1c2f380d90036008402381b3017206bc0d887d2808f05a43ba804682c709dc06c85770ae215a42bd8341059e02b40c9824302c61b7c60681b282c715dc2b88603015a06141cb8f6f02d2058c60343978bf2302a121c0ad0af615a42bb85710682090c0d98f6f0c0625bc2fb8c0a859f0b3c0c988fa859f1b9c1d38193059e009a13bc57b0ad215dc2b8838706820e2413b839b01b201b414585e7072e240482088c8872f02b46978d2d0bee176c47441bf815a06b62fb8d2e81b303640df883d07320e740d642cf8626027a0dfc0d905da01b4139837510ba0d341cb87771e8e21741a6884081b3036431f82ce81b303641cf839b035b01b442e85770ae215a4144828b1066179c41685db008e06cc7b781bf10c90366036885d0d2e15dc2b88569035e15ec0d6835b074e09dc1c28389070e20ec4328341106617dc7248d2f1d6203641ab828b105906b6036885d0d2e15dc2b481ad106e0d4c144828b1066179c41682030bb6027c42b85b51d5e38ac40082a106fe1da238cc189104d1bbe3e3877c8c7f20f40ce818d0c7e416441046d78ae617a227cc527083613e2363c5df18091a3e2ec87e680071a3c00186948d430db45c746458a4e17642a986aa87b70c641ed40a5814a32ca243c301090d095e036825687730e1c1dc45ed85e23102224c279089110fe18687f084ab0d7460c401180221a82110c6db087d078600d81e08433088410c40d984aa0362281c69b14fd0ca61948bea89d709e464041df8716077a25ac34f1851121e1c5864484470c94111444986ae256a086c5870219108e0c98bb887eb1b5462442fd87121b74137411b8dae046a167c83110790ace82c809e836706c40d9869d07120d1213bc5770ae20e2480f406d80da0acc41382770312215a159c06d05660b3c13b8856859f0bf403687d1070e20cc1c488650bee0dbc29b884908d60b3a17ec06d04e600740c7882080db01b4159c277033901b613b82b30fa2064c03642cf8dde203a036c38718e615dc2b883890c0623ec036896f015a0e6c13e85f71a090ace13b81d38326074a156c53b096909de02c809e833b06740ca81931079067649a819110ad058e44f85f71189046605a85f908b2347a07ac4231fb9034636d826e816f0bf427540b3852203d2015c53707e900960d981ad00560cbc0128313057e1f040684025816600940ce802b070e0e141c4836f013e058c05b8279119a237c1a98feb0a3a338a05bc02b070e23241408832816700940ce802b070e0e141c4836f0aee15c404f831d0c0602cc2e485cd02c6046446488fb11e6147405b416392de243416788e8823302cc2fb8e870d0a3a1205bc4710bb6376a012c02b070e0e141c481af003606b40108119121a25cc474891d1202009418d80b710ca02b413b8ce519fa33fc1668cdd0556057c66a402580560e241c3890111d2080c486834f033a09e41c48385123a225c1788121004a006c09e829106de30843b487550566060c0758e1511890466015838702c623fc00e838710e6063c08c88fa82c733ac34c8162843717ec05a8f4482c700ac1c2836f013e112410d8d750dc623940b189188437086c0b182ac8893027c48589070dc6140a156c44911bd086e48a818f10ed06760158387070a0e240ce821b11ca25cc485891911fe07461a781d084370ab401583890436121c6ba818f112d121e10d82ad0056121c6ba8387031e21ca243cfeb04360ab424385039aea063c43a448790263d1c34b802b070a121c4678f2f1221121e409802b06de0a443758d750893063c438421b80560e1c1c4821b11d2233446483531fd6204c7a387df11b1086e2bb8569033a179c2b8802b0d8e0ab41c383890436243447687c31721086e0158387070a0e241b7821b059d074614881d0859f0d5c34b891d12020a442da82032005086e2bb85690bce15c401586c7070e0e14167821b172223ba167cf610b690ab60ce809f00560e1c1c2838911be25bc48a88fb120e25ac148835303a1067604f863900560e1c1c2838906de1b8c102849b033a237c4b7891511f6241c45c895d129e))))) (q (q (q (ReplayFast.packedGroup 6 0x259417e8936873f0e7c49882c5031e22321cfc2fd0a3a1a5c1da83b30e161f2c2a1846b124908de4b382fd127906962f38428834303b40be839d12ea255c1cb897110ce11b428e83af076a0ecc1cf8089086a1e543ac87a9101206944a1835f0342258c24f849d01d618e431e890f06260b0c1608339074608dc79788ea873f219c1cb8971073e03ac0aa81a512850e7e1cb897110ce11b428e83af076a0ecc2ec84330f2a1d643d48809093e258c0d08c8b1285068615b8899072e06844b8439d873e1b541ce87ae873f131c4ab8397073e170424d8f3f06da312422687851f0d0e7e1b68c49098e1e241b68c491296126c31c8397075e0ed424e87a51f3a25342e982fd0be20e7c49b44c786da14dc1cb83af076a0ecc30187af1e7e126c62485d70c7216e43c4858d089a259426389588f5f1b8c36a89428c070e5c30186d512e225a4235816512c6120c32490490f57068c44c41658a360ebc1d98165192e10d20b2c3af076a1e543d481648c070db429b83971e7e126c62485d70c7216e42c6844d0b8306544b2458d8f120e5c1d783b5076625c44b184c7893a11ac2e087aa889b19042cc83af0762174c1568eb682fb05f41c1844d02f90e7e1d883b3073d11361cb88bb07620ecc2fa86c1102e1bfc1cfc461089505f607688b5118e05f417e88aa81db03b41cb88bb05f3064c414417d872e065445d40ed898e0e5c17c80ed10b205f4795878882fb0e5c4a8817d1f3a02bc1cf417d8a6e0ebc1d987910f4a11340be8602889b0e5c1d783b501d6042424f895e81db131c0c982f91096115c70a80eb0212214464b80ec85f31fc43f287af05f21134410884b08ae0ebc1d9854309261f342c6882e90431f941d783b3034a2494236854309261f34469858d8e6e0da44c28434889b0be43f8839710b22544226893682fb0e5c044809302fa0da447042f98f5e1fc43f28397075e0ecc0aa80890b1a21644a88603072e0adc4af83af076a1e443ca8f430f52127431c863d058a24244b882f90b6e245a2c6c7af02aa02243f887e5075e0ecc0c9884b08ae16323e1c73721611ebe3f887c3020e04243d747c3820e04241cb81930f851fc642f8397032625b23f2c3970a3a149c4a847d3875e028c4ab4789872e1f443c4895e8fa3146428d894a8f9f065449247c7872e1f0e4af83bd12111f060ca893c8f5f214441c83bd8d2e0ebc1da83b30a4618f41de47a3875e0ed41d9851901f91b363718026898f0e5c3d1888f10da131c28d8882898f0e5c44783b1076a1b3432b84c70dfa1f3c3e085428d9b1ebc44a87c311321b5436647c3872e223c34c87c30dc61b7c43e47c386da0ebc1da83b30936312431c83bd11111b361cb888f0d9a0e243cfc19510f91b3679f85d7075e0ec41d986cd0be21f04225879f0e6e10cc44147c1872e118444747af8f8221e434b83b507621ebc09684c88f831f0444c8397111e065443e835f18d91ebe1da83b30f5d1f061cb888f0abb0ec41d985f508c2157422546df88c21b7a2c6c5430b1a10d23d1c18f0dd30e5c0eac18b10b101263748026808b0db429b8045005601240ea90370b361a821ccc30107311e26290895081db0ebc1da83b301d91e1e26e84388f030ed41d986990e151dde29d8c3081db148421a80ed093d1dd63738b5a8eab252c15b88828e330ebc1d985271c0a3cba38ac52f0dca1532386c45d08711b7e1d883b30dbd03f607e849e8afb0ed41d9857c8ddf00fc02f80788c870ec41d984590c8637822bbc459089515c63ef8c8d1001121e13d834d08b217e43db444d869a149c226439b9bc21e841cd444d875e0ecc23785d91c0d0eb622c8cf087370ec41d985f5187d0e5e1cb848709e60e6c4a1839d8322219a1cdc4870a5e0e5c27986a30dca15442a6895708a614e42b888670f3e1e8c0c58185015e1cdc39383ac872f121c37083970706121c29786a307620ecc2a88453109602bc22687a30e4e060453a839c872f1bbc2a88487072e1a8c1d783b308a615dc25485710736175c3cf85210e6e10ca377c6e1090d15de1d883b3107e15dc36fc6430ff91ade1d883b308b2387c321c5f519f1180e2378434873f0ec41d9845b08990e5e34c84870a5e0ec41d98577015e11343cf87a30e6e0e5c39385290a42062c0c886030dca29d41cf460390fa24ac79588aa8ad30e1c81244878ad2121c30184530c86062c42546038aa21b9c2b4818d031620fa2b4c4870c0615a2341c5d9087515a62b4857788b211944254569876a0ecc3218925110615dc2b885690eca1e7a321c697075e0ed41d985270e1618fe3c88df48c07121c2f3c3b507660644425857d8a4e176435b4487890e14ec4ba8e1f102e1bfc42f83b1076602bc232844c8a071a641da83b30949121e1da83b30bce15f42a88503127a0dd436d89750d32121a2f3c5170a9615f61d984530762217c057844d0dfe205c214857d127a1b7c70f89748afb1534298885f030a2302281c3b507661b7c281457b8be20f622bbc2b70aee14ac29388b08aef1a5c1da83b30e1a1bfc2b8c3b10766112c22685f1015e13dc2fa88668ad31a5c1da83b10766252c4288527015e1e1c38641e78bb2079a281c9750d3212961c184878dea1f92214c19110bd046e1c6811a877b334c38a43ad873e259c46088950c660d7c182891a873f0ebc25483610bae) (q (ReplayFast.packedGroup 6 0x2f8c400800704023d0c61b420784de08dc0b082b714360be4511905913be169c4008f43040e26e4143829a840f001411b826f056e286c17c8a2320b2277c2d388011e863f7435e85ad100e1cfc406863d06a63294075816f02920e4c0d3872906be0e0c34b8853208a27bc148865b0ee20ad410381b90fad0be61c1816104e60be414389cd142617dc7e742f993720e0c0b082730bb6115214dcfeb139909be4d1818713fa058414589a3030e27f40c48a232056114c0b082731ef626e207ec5fb01f908de4c5818d13fa060c4d1835f031e288c3738cfb13de0504090831d0dce06666ca815d1b610586137819913fa061c4d18f87011208dc7958a1b06ea05843708f3f0c5e15442eb8a2708a6284c6f0852108362eea137c19913fa058411b826f20b2277c17c8a270536047e177811e861f3d0c54142f9846e058413782f9055a26e217cca25033227f411b8ad708ba01dc504429b944a08dc0b0826f20b2277c29882f913de0a4414d83691f4e284c7998a1b0a4e37ea14dc23706420a6a17cc23702c209bc186829b055b01ac0ce429b944a06644fe89b904fe176c2f58e5084df06644fe8187134509b670487de846f06644fe818d1315068e2ed8622833320140b0ca23034605841c4819913460d7c6a0419982c2288c0cc898b0dba35d20b0ca2302c2068a0f1c63d096507562ef8f2f0fb61cca0d2c5a710023d0c35f86570b8905860b089cd14460ee40c489a282c3288c0b081a3832a27f20d0c5fb08ae33da0b0ca27048e288c0c489a30bee3fac40988171e8e1fac0b08a250a3a16d44dc8a130bb211ac3ef86a50c420d4c31c85c913be0c3c0e1817d03c61a420b0ca230dc635d40b0417d870a0c0c3134161831e262a08fc22113dd036e14380da81471b9c67d4005800a062405140f98536047a076c5d11f35028e0028397030a2162004c5f906fe3fb2002c39700120014051895f01da259426e84df128e01dc44740ed872e002407c888f01da25c417e818d126d03b600483970146257c076896d0a46140a07cc3970012028c4af80ed12da148c45d83af076603e44b887810f2220042d389090efa2544044868281f30e5c00482fd126e0e5c004817c81db0e5c00480a312be22ec00283af076a0ec41d989510f12011407c896509be223c0d0897117de1b54162890909363cfc07689370c82191c3858c65055a129c48b812d05de308c62d81611c2906861cb80090146257c3c4895111761e0407686e3126e05f60c8885881f300241cb895101f21b5435b897081f3028c3c48009072e25444af88bb01da3e743c0897104de174c1c785f111fa02d43ce40ed9e7e175c24d8639075e0ed41d987910f4a10ec251808901d600aa051c009072e028c4b6895101da22ec29a87bb0afa24da076c009072e22ec08481d5111d032e36e802681470e5c00488bb06da08141fa8937034225c2004c2f90012028c1c1839a8147032c00280a310a213a441140a38196001442884e700ee2112004c0cb0012001407680a308c2258c28c8397075e0ed41d98f8701121f4c02284790f2231ac38540a3800a002406580ed01f2028c0b2c6d50ba63cfc2df817c81470654051816482fb1b542e985cf04d903e636a80f88147028c0be40f99e7e0ebc1d88f870f0a3afa076c97512c2136c0ca82368197002400280cb01da25d407c8895056e1f0207cc4e3031a08da076c36d07ea08144a18f2b0f55032e00480cb040a1adc36f89248197032c15b86df12790026002800901da03e20bec17d09d2138c4b182fd12b105f644c888905fa136c44640f981f20d7c1d783b10a82063c44c82fd0dba223467d84e1087221e40a0812d1b3636842028daa81f3063c3cf40ed8012001407680f9056e1f3a07cc0ed032a028c4ab82fd1249028e0b282c512d2136c4b14009800a00240be81a309b6138c28e854101461b7c07c40a381461d5207cc92b124a3e9c07c88d28347138c28e88830a82028a0bec94d01db150407641659262136c49540098012147434b83b5076605940bc88f7068e18e469f86a882cb002400281650a3a1a5c1d783b5076605f43be80890e1615040c98791086a212a0bec51d0d2e0ed41d99061032620e20b2c51d0d2e00141d783b50766150438587911bea252a004c18f001103f6101900681f3177c38c40098012220c076c51d01471a5c1d783b30c7e0ed41d9870a8013115c441400581da0014004851d0ab9002600480ed000a05f405180f90d323854075818f0f46081444440f980120014065c18f1129028e00287c1001203b400280a30d320ed41d980f90196146c357854281f3115c065c1a31105028e002817d124a146c1b683af076611ac0b2854312561f3439b86f30865002600480ed000a05f4065810901d61a641d783b507661e8c4b08f870fa2252c04480a281971a641d783b50766385449e87bb02aa145c044895301471c2c3c880a280130654002c0ed072e06941cb817d01da1ba44478699001200141c982b712be032c0d3872901fa1c3c07580f91c2a0ef44b640cb872e032c366896c81970e5c374888f056e257c34c83af076a0ecc29187650f8e1c2c38f8311020e1df43c88951011210d40b380cb023a2fe20d2c93703430ddc321895081fb0e5c1d783b50766257c3c480fc81db05f40768397073a06840d28237073e) (ReplayFast.packedGroup 6 0x8440088090eb210ce20d8adb0865115629f843908fa15a220ac135005105960b28193082a170422a85b90a360bf41898515117a0e040c7898f08d617647f585f7101e204c1398f4703863cec3528639176d11560c984150b8216342dc816505fa22f422a818f0afa263a2e0c18f12f916e60c789868b1b063c4bf441582ca0ecc2c684148aff115c50c41a186fe02d40d0441582ca0adc0c982fd0b5a105451089cb0afe287a20ac19302ca16b418f8415139227444e0846b0b4e16e4405441582ca0c7c2df819305fa16b42e085b9082a16ca2e0c81910163fac51685a713c916e62df81650eda3f8421c84158b7210522dfc13501fe059a20ac155056603fc27f8041041610522ddcb090b1916b63718a808ad3139c58541658e8610d42c6816489c727e42b48a0082cb1d0c2718165032a16b20b2c43502c916b60c983690e8605e44e285f90b59138e0ca874303260da40bc89c513f6275c50184e31fd627dc4098f470b4e280470a8f8701fe16e604c80408b5b27144fc8a0113f6275c2d380b508ae106c6f7458d820e03a43be8099005204e439641659c2a3e1c07f8099005204e4336816509ad15fe50889dd0afb0d4c172456988d600822afc099010e13fc15940b385e202ca2aece1d1fd5012e1b4804a8a831f0c39944e3938a280c4fd8feb08e23ed47f0448f891e032c21684b30936190400e8605058a14dc8048361060a070433b84e30a0740ac278cf8d08ed138e2598007098f064c01344b381961b8c216449f910e020c1a2849d84821cd435085650dad123e065842d0a2a081464185371f2a044c21680cb08ab1b8c21dc5371f2a30cc11c9022801b00640068116805714dc015442d800e127c0038191000e10b4065843b031629cc7958ba11f0e02244ec836d0a5e1b8462b87630c8e3cfc2a88bad0bae41fc2dc8453205e1a645cc8521015e17d43f38d27091e3452216c0070322032c7c3809908763854003818b14e603fc37083bd808235ba14ec4550d4106e60e98c2c8137026c01441b7836e06e4002402b877a0e3c1b681690d362fbc36a849b1e7e190432381c1049a083c2538241053a044c01543bd8daa0fa413b814f049a19ac616439f8cca09321cdc0930bba08a2193c5f9207506962f185e101b105862fc879c8197032c1398161000e0c9c1cd87b3050206921cdc327019609cc0b087b3064e032c0b08007050606141568ace864f047c0658007064e0a0458b4327823e001c0b08327019609f42b38b48864f032c003828307390bce08382f2834b0a0c58040cb8196001c1cf80cb064e069458c8161000e0e6c7fe835f17a63df42b48b4a834b0584193839b06ba15a40d2439f830a2b920d2c0cb000e0584193839b073e2f4c0d28b4a873f0d74527439b81960e7c5d541a5834a2f0a193c0cb023e2f3a12ac5650d95032e19380cb093a0e6c1c38161000e0c7c37382551eb62aa400783bd0bd61e2c56f439b8196058424e80070736001c05e80af0c0e1b9c2168d2e87370e247fe8ab915be40941ae839a893b058406584b3000e0e7c5d6849d20b22d841a985d5173112ce0038763093f064424ec185159d115631c84a2864f061400340cb82c2001c21d8393064e047c22a8ae308ca032c5e885f5063e1e6434f8b1688ab047c21d8393064e058400382c517a20c7c34f9041162d11362fa80c28877001c0c8839c886b0da437b4327800e0e7408f8327030a2b8a214d0430f1d0c9e5a48007015a05845e082c5064e2f421f2cf750b4d0e760038193175108d6143857e800b0e74002422f845e08d41a243bd877a024c0488aa8877b2c3c0478ade876b041c0b343b3820a026c0aa416182c2001c0c58a908763175c2918c8a875f17c482d416182c20e7e0c88006800b00142af439d800a1b3a1cdc79315510c8e05885f90645058611b816114e6001c1dc839c82c308dc0b08a7314a6001c1cd839d830a28f21cdcffd015a2a4c2fb8323150d0e5e291863d19090c9e2fb83238bb211bc13e87b70c4a0c9c1918f508613176429387f70f221d647a188090c02378217cc28b02f90a6e20c85c309e109be2dd86b10fb108de0c58006840f17e405886fa834b0f943d08fea81870d5c0614161823e001c0c58a8e823f064c003409d87121b745304007800e02744fe81951446061c4d1816104e61b8479f862f0bae289c5598a12813b058414589b9000e0d8411b816104e61b8c18f873d19f604c41b7838713de289c4e6809d0d32080c511818913463f447c38f3f13be02242eb8cce813b001c11b831f0262289c34c873d070e27341bd816104e601644ef82910dd61d3404e4007846e05841398a25000e289c0d2820713fa06540c383751446268c82c8fa713be286c08f83ba840f06945128007144e08dc1ae8a4f1446062410341a5944a001c51381a513fa06540c38a230ec6268a0d2ca251372001c5138389046e0b1436e89a31ff206240d289de840f0b144d141a5944614ec6188a1b1f7e284a003c23704de081c4fe819514460ab411b826f040e27f40ca8a2320b2277c1a6838302c209cc00389ef05de385a003c9b9046e081c4fe834d02c20a341c5830903b2001c19882e30cae1af44098f470fbe284a003c23704de081c4fe8195144641644ef838b0bb614c40b0827302f21dfc7998a1b0112148c31e85a7034a))) (q (q (ReplayFast.packedGroup 6 0x6bc4c380cb0b3e079c4c3835f0dce33ec2048a628c0b02bc319459f835e261c5458ffd03cf061451c41af835e02ec065859f0c3a13c42ec86e70c0a32a40f3461d8176032c0d7859f0f06161c04486b70a4e1764184897f06a629f22cfc59f0eee19c22cfc78306be3ff404489911532149c2ec86e719f629ac05784c3176a18ca0d7c0bb035e1b9c2cf84f10bb21814654861d08de2adc0c28a308c3b25e430e897c8b3f02ec06581af0d321e0c04486b70a4e176422c83090b3e262235bc6e706be33ec065898f14d210262fa80af1e8906be05d86e701961adc33886cf09e214ec26c8c2b1fc6027424085d9058e06bc0c28a330dd202bc204837b0e4e06020d7c1151fe203c436f81af1a651ba60968a328dbf04547f8897f01e234cc31e85991a691ade3c18ffd0112264454c8a8d08de1a5c31ac5270bb2167a302c5eb001e1adc66844f1931e061452040bb89e2261c0c28a39040a32944ec8a87130e1b9417a83610c9618d43158c83193e18146548a630176294409680ad04fa3372278c6e5205213c2367c989030a28ea278c3610c5610ec17a8641158212a437281c1001e1adc33b845909e23322338c991030a290a21dc6e5087618d2331c0ad1e8909d629c871483cf17d41c18fdd10263d1c13a81e68c8b149c53e459f89021f9a2a9c5270aa50ebe1658f2e82531b2c09483ae875b106c2fa83ac8253167c537898308de19140948a788c8b1d8c0b6459f8dde05b431b80890b3e1b7c1a686448b3f06440b68637011213cc4c8845908361ff440987370dc2124479f89890bae33d20ebc1d71e9d0ebe36586eb0de60ebc52286a30ce10ebe35185eb0d9e0d340c8897b0b3e1ba422c8ad70f6e0ebc4c8459f8d46167c1238663051a264436d8e828def17dc0ee46638a4e1a8c2cf85f70dee198c52246f7869a0b92379ca6f0ddf06444c346eb8d961b7c31a816c8dd306444be46df94ee06444c746b38bee09d620d84590dd1075e0eb827485530aa435946cb95121b7c4c686eb152a061451f83230d951bae36f86cd13191ba605a8cf08c9f116432746dfa042263236bc38b03b20c2c0d88c60895f14b425746d18e4e1022106c333041a221a31ac6e10c691b3e13f828312f51b2e1dc8a548d6f1adc0498091145d1ade4bc809512f51ac636d8f40804719b4011423b8476387a23ac47513d51abe1ad8cfa8d071d7c55143b58ca21a52062c3b50189088e11186ea8733192c1cc467b86c218aa002c6d10009130623585430f961f347a18f9d0d32106c2fa86bd08961304376466993b2327c70a465b83fa196c0c7819514dd196e33483b90cb519a60fe86688ce3260c4718a768bab176479041fd8e860bf40fe45ab87823b420fec1fd031e011430181cd0baa3e1c2ee80890cc907f63a1865b031e0ee40c4853f0b5629043388e8103f919c618e869e8c6b0db429b8f8713b2385462486348cd72efc500465b8e860bf432d40c38bf2030a334c18f031228e232dc65b0b73064c2dc465b8cb617060c985c08ccf1774332ce1f0ed61cca32dc1a10ba9193e13c8fc08c47146c6b2461d86b20b92059c9bd135e26b405989b68c07064c4bd45d5832622f22d5c1891485167e2ec85dd1499118e2ec85dd15f10236046809101262a6a046c08d1329115e231845689f302bc30140878cf6021a1cdc2810735102634b84f8876b0a0c311437d8c3a175218ac3110769012e18a804a85e70c54179406d84f201b215dc38505750b5e1be82d681f319a407c409d86b602721f4c4090ddd0d461048350816f0e2c05b43c98b3e0f220f0c3e903c1086634b821885af049416b4401880216aa1e2c04513690f0e2318986800b0f141e180048c871b542e9463f812a26c20f3ca3103ce295a13ac34b04e918d660b8113022d030e13c80c284770d6411d462384fa0a04575462185022bfa22bc45713f100f6343803c8843099432780d884231084108461b8d02135a308c68109a9180e05a89d28c03176450f45e5807e40da122c4830bca091403c45e5807e00ec256424580b6017c6ec41c5838a179209ed053048a313c09e45e78832160e01f8bd68a2315842c1450f8a22143a2f1ce6d0baa3c3c30a8f128bab184430d8f108ba311ec64c455f89fa03ec69e84d08a1f143c31a8344810f00a404d80868417082c2af45c38ede279a0efcb7b16f20f045bb40ed81da077a2ddc4d509a204e47ea458d807e1f22079c53f0b1903c607989a1131203c44ee458d88fa16cc786457d86d23cca09ac139026a026c7c341a58a6e19c40d28276887f2fb482e843e8567026c15940fb89fa03ea2b4c51d0a32287a20ac6790d020b02205c68b05721a4a0d2c6670cf20694350433b81320a1e09c84148137026404d426d8272017c2694165973a2e5c2d38b5c808b14fc022855505fa14fc022855503da159c0c48045032605944d3853f03da15543718dca82cb14fc022855503da064c0c48165132e0c444ca89a915fa3fac4098f4705163cec0e1833b176e102c79b41658312064c022899513520d4c7f588131e8e1f7c4cf4045808a064c2dc81650e860a1c1c382fd01b600c445e858d031e0e0c4c7835304d901160b28567008911562308020808b0da40bc819314ba16ec0ca89fb13f2275c2358569140238547c3804501fe026402084548ad311ac34b85d90b4e) (ReplayFast.packedGroup 6 0x9cc2eb819313ba28842b189ed069e1a641018c268373064c01981891341018e50c8feb139100ce03b8c6f00c603cc0c980b7087206e428c8455006a0b145168033077227420dcc19308e2278a031c0f30326062403189a681e700d437180f280c711c421c4035832a00d403183f5032a1efc19a81b90822107408487390d720efc04484570d8d10460ca83f500c60cd42ef8f2f10121d6440086970a3602dc0c989d708ae10cc27141b987ea065403183351e5e20243ac85df0f7e02dc20881b9083b064c4fd4411885a3cbc40387a910021a5c28d84db0902124c23689d70c7a1092031c7bf1f0e02241fa81950326018c2ee820f0cca280a031c7bf1f0e022479580b707ea0654333841100c61b542308f3f0bae10743278b34883b146c32784c316661cdc26d90b08823146c5d38bad0bba11ac26d854087eb06541f5c19313f10e96084848306ce1ae2107c6430daa0e920dcc1090af21ae2031c5370daa0db41f586470c821a740b48063071e06e4107849d1c290fc65f084a087a30e3c3378a48878b3c3c7618431198504ce18680e7071604cc01442a7854e39421b3c1090a6a4124256864d0ab103f614080fc868736a478584bd1dd90b761a482ef09e1093e26d8020816f02dc28f85190a36093c16e42f7831e064c4c442dd831e28e42c38a84849f02dc28b8f5f03262bf20eac77d1826044c083831904ae0934127404786ae011a069cc35101d02de0c4818f032a02dc06981d5148a28d453b85870cb60bdc53741d586860b74069819503260d9c3be808903aa27e21b3c0d3032a00d60c989b0800b04b4240869708d617642a186230b461f2c3e6880b083e107438e87ad0e6e1f7c7ff8633082213240678437064a18ec01a866100a200121a1c0d3016e065419ac19314010b763df80d3813a034a05fc1e5017d034e05b8195031e034c16e8587066a29145378a770cb60bde47a82f6866b0b7406980b70efa02240ca8193140227e40ea89b081a702dc0c78193053e0c4c06981fd1636263c45e897b04e61132069c0b70bd6064c14f853f037a0cd40698077087216cc23e84e11e090cd61dc82dd816e06240c98145935238a41f840b7816e2fbc05b83c506ce06540c4853f05ba192c1e883f50daa05141a1831909f62b3419a8881158a2b3c235812d09b6150c3e587ad0822195c34690a309e90f161c481310db20c445c681cc816f06540c7829f078a10847e8858703fa29e432d8a71016e16f41578a5e88431efc1e2c18903262b6428a836f070e267c1e2856a84af041c1b2816905260e2c12b82fe84cb111c264424d8632099433683d90bfe17f412684210b261a422cec77d0226304c0a34301973e16dc5bc40b78c961a840b4836707160a4c18082bf17ea167405b40618de201822d0c5d909850d0e36a834288533c346d584bd1ddd095e5fa82568787368c2628ee484eb11ac1e141fd81a6167c3a18193013a063c0e688bd0a2a161c4c4856909b63fac40c876d0a8611ac2dc41e78da20a8a08fc0af0df1034e08f80d30b3e079c0c9818906fe07f402282fd078a3f4415b877d0112064c02281bd03fa11ac2d08429137e26dc7f588130e6e01dc13a45a1937a1dcc51643c593263f344d441e78b3e196c0c98189133e3f4450b899f078a079c2144033806610e2214c20304f210a42da40d3885a06542cf819301a6196c02287bf136227e40de8a01051a03142f58bdf0efa041c17b846b1a9a27ec04484970d8d034e0c4865b06320dfc29f864b0b42170406986b315a918762ed83570ded170636a83348b7b063c53945a19fa2196a2cfc56b032627022b5c56b0b810abe2db865f025a0aba2b5c1930b3e15ac04e823113a60adc4e489cb0b7a0114117846b019616844e145bd8ad608c408381550112064c4e4809d13a6167c0de86648b43136c2db86231031167e2b58515046115ae0ca81931389158e4e88205139511c628e85b508e2359a117cf5f0a02041c0b4831106b60e141498015045e182a118c18903262652021c043010608c22aec0af138911462db89c2871b1bfc1c640c3945e030c520444b934e030c4c943f1934e16d44c9438d8972112a1a5c3170d210c9e26d855c855f1ec420842a79a9a0aac1578dd70b4239fa10cc34f06fe0862152c12d0cbe2482115c52b0d2e0d3c04a822b1e5e200440587690e020a92151c37f1a9508ae2ef809504563cba112c22506a61a5c1534299871a19bc186813382660a6214bc3530c7a148c14b848109ba391a112c74d04490a862918a7c844b02d419342198406176c34b8225054208641a242978c7a0a5a112c6971ef20a8c5fb8224827f019c09f42d78c62158c32a40d98b7a0362120c3f1087108ce1208232824b0b5c32f81250d050d1613c8f9e8363117422840b7836202da175c0b50bf218cc3a8903a837315ac2ff81b884c70d1413182ea83af0d2c0eb44f186ee1dea253c29105de33a21edc5f704f63a1a1ebcf550c65018e36a8062861311646ff4275819e10e20f3c0890ef904a607583da81f302d40b040cf88ce2672031cbe70cde129c186850509f617fc2fe80f901b2191c03183d681771b2c094859f0176079c4c340bb8b3e02ec30e827509e2176429386710bb20e0c5f980cf061119c64bc835914f918762cf80bb05fa19c22cfc0bb035f14e43ba40bb8176)) (q (ReplayFast.packedGroup 6 0xcc00481db0ec628b42fb8fdd102e1d3c035819d137a0fb403641db800a06860c88a28801300cc00481910341074622987ee834306843b181d10d320db43bf80891e56272c24086e10aa23cfc4e484530bae1fba0e8c19113a5068600281958322273a08dc3cb07b6114c039854e801300cc0ca836d0efe0e4c0c880090dc23cfc6478b5b00e60f6a004ce1506da1dfc34d839302d20024370849b1e7e1d8c119400986da1dfc0448349023609ec3708f3f0bae06844df8f4f0e821d2c00441a19e7e14dc0ce85e103c1065601981a1000a1a641b98349032209ec7f5881310363e1c70a8703011203fc800819513760736035809a834300cc002819104f628ac1c98f870daa3cfc64780bd016a341a0b0c21b135d00ce0b0835f0066068405b81cd03a21b9c1828409165d07460e6803302c2068405b82b706be02b40e8830503b617ec7a288251701076e5f28b8283a3058437381a0839b00cc0b081a1016e0d7c4e886e7060a27cc25a8dcb137906860028161006606845e28a29169e17dc13e846f070602b47a2880f170e0be445741a1800a0d7c36681a081fb001407e8b12834300144e786e3060a086c4f841959f2e088a0c9c6bb017a181c2fa8d05015e1aec30389c50bea3eda0c7c005018a27fc59b8f7d160505860198161031e280459c8b9d015a09f40c98fa7108e17ac14688cb160a17746814193973a20945d2418f9f0e3cac70a80ff0dc23cfc64785d70112063c5ad8d6f00e602f40578041013203142fa8d04831f1a644fd89f9090214842a884530fcd062639a8b1082c3001434c8baf173627fc59b83831e5638547f5827d08de2e8c07588131032369c24085210f4e1bd42eb8427053905164df89d305d627d2022c0bd0c0e076a019c033028a01140194145856e02f41628b53179205145e64033800a00cc79580bd019e13cc59d8ba7173e051627c86070bf21204290841b02c2302438340cf800a02f45cd89ff166e2e8c23c80af08b6106c2408521084a0582022c2c5008a02de372806380ee35ba022c0050d9a28aa019cbaf0ec62eca010c763140500460028a2d1ffa28a2002c195031200140e6802107720042010c005016e063c0a284470b72033c11382e506a625fa008c743000b008400280330ace064c118899f032600440d089a8800b00841818193000a008405b80331f4e1a8c02280cb002215fc235806314220abc40984751e8e08bc2d389da800b00cc7d380b70d460114065851d002200140318395142100160198fa7004202dc3518045019600440e8859f000a28844ee85d905ca17dc1c0822f1b4e0c944f682a504963d12002c0b700663e9c0e8859f0d460114065851d09b6150c3e58f431fd602dc3518033008a032c26d80210a3a004443189e5045e1df4002832283a31a8c0198045019600441a9824f14420b944e54021816e14fc010819f8846266a010c19300663e9c0cf86a3008a032c28e8011140627ec4fc84db08d600842a189d70f963d7c7a185011fd616dc2e189c4816f064c1f580b7134e0fac05b81d115fa09244bc867b13323d7440c876d040a3ca427489a0849319ec4cc8033008a001c1578205134107461f5899b016f02dc0e88249031e263a124c033056e0c0c02288d7142e287c4e88327091d074650080b787e20cd417b8007008a19ec1dc80b7031e09244bf897d03a2260217bc3350cf6063c4c082af040a0bda1f8c74300663e9c02289fb14ba27e424784db09810fae0c98011145a26a450188bd066b16b40194323802227d2181c5670065033e0c7801103262642061c36901363db2008c3030186065429f8555016e1d0c3be8099011201142168fd106c60c8c3a28335083a0fac26d85d908d6150c31183190f9a202c39b86a5019e18e421c801100810c0e18180c3032a064c4eb43038606030c3df43ed815e0fb2181c19506050c8e0bc87428607030c181804500661d0a181c0c3085a1d0c0198fa714ce115c20e84db090200842a183350f9a1b541f84283850609fc4db40c381861b74654803307720732124c0330c0507f614483030d8a350a061c0c3063a04c2061c18f089a111c0618045019611340a2835d0b1607f42dc83230bb21a5c4bf83531896200440486dd0fd633ec1248980800b0224002444d9baa030a225c3890dba3512223c19312f9030e36e838901860d7c62a40c3806606240614431816a2652212cc010e0d0fc624d87a70c720fc2210c81f15fd0fb605a89d0872314d43a94233872208ca1ebc801072d030e0618a3086cf0d9c42341d387da074a129c66d0b76174a0d8c3d70361092638e837f052218cc3b4824904a6189220fc5d905de1c12208c5231c2503b628380ec87a30c2c1e842758aca1b5a0fec275017506e62cf8b26828b0a7c0fe40f389f6157a076c4ff01d900d62fc8abe806706240c9803501e61b746ba803500660adc102844b05122652079c033006a081415b8144814b02940004033806603cc0c989b681e703cc01981b9032600d41628411083e0fd44de441f832626fa079c03300ee064c07984e71365104605b8193135906e601981b887eb38a42d3436f8666329a0dcc1930312264a019c19306de00cc01a81b9016e277450f8569058a28841a78d6886df00d40dc82c506be00cc05b86a30dc63e1c39e801d0c563cfc044836f070e) (ReplayFast.packedGroup 6 0x169c4008e1b08362e6a013c005004e1aec0198049145100ce013803300ba064400284a713e101760138033001201740c8800513760ddc13f80050716076403b8a0b000a26ec29b8a15068208342ee846701a501760048027006606440028377142a0eb405483508067009c002838313fe1b0c5cd4027800a002400a81a1001200140158191145500560028baf00562ec2004c009002a416401389c100ba0d7c15b8ffd164a2cac2408033165240941c28b1f025a197c0578bf901fa3d1202ec01520b2002401389c103222c82019c009002a41640138f2b164a12047c380890ec62cac34c86e10aa23cfc22985d70fde2c8a013c01520b200243b1805d06be409437383850c0e02f401981bf004d00ce00a805d06be40941c282b700661d8c82c800916de2d64240812d03ce2db202ec0bf00ba00cc00a800903224164579879316b902fe156801480bb0174019801520b200244eb834d0066005482c800905ca276a02ec0150ec641640048b67002a1d8c004905903222792019c0150ec64164004803306be40941c280b716ea086c5ab4033806600543b1853120b2002405f83690c6e017479980d706d214c40b4869b0dc2053c79f8213031102fe05f8033002a416400480d70a621b8479f85d7018a0a3408d819280bb0c342989059033a04dc02e82e70ce6030406bc19116c903063708276817f00cc00a876320b200240c88b66806700543b190590012278c4f28f2b0dc23e1c34c89dd1e7e154404484810bae07444ed40278436275200ac005001200540dc89cf000a161c5a284811ebe145c5a0877d01123f445a78191166e0b145a880270bb211bc0198b2d025a197c2db8813102a1cdc7a386fd086e34e435240339ebe140418c810706ca05a4149860b02fa0aec20a80be802b002400a8033000a0b141c9816f029203bc28a877d0112030409380d7044e17dc3318b7e81af00145c48bc7015a18cc391870901ad049e00289f1145628541728325034e33a43958766818300145c38a2901822f52077c00513c22d545b980c1815a2f92021c2cb0d5100ce004801501de03041b2817900660644002836b17362e8c096804281af09f423780d681830014004801501de00cc4f88005025a0d9450a8179143a010e24081e680673f44055401580120c34019835f0cf60b1467d8385002a010c08382930c1610540f28c3c808700144f08b7316e2089c5b54033801203bc1b2810701820bfc1cc86390156010c0198191000a002407780c106ca041c17f8639073202ac02180331ebe145c5d881a9173500ce00289ff145628741a6803280870d94083830d0526182c0b4814300861df2055c005034202aa077c0050117022c5b140ab800a2ebc7e88b62811700140c889e080db176c2ec8b0c808b00145bf879315ed00e6002837306a628544f8827b0a4e107a010cf8706da14dc0b4849e801300840c88021072601140368fa7051a031408487d900720022036c00500da0654010406d808a0024010806d1f4e0e4c14680c502121f640c880398d4612dc14f85eb037a044c4658c131a0605fc6c08147061a00e4153406d8322001413d8fa7108e26ec04482190bb6075a022c02103220024022806d13a60fd44e5406d80da01140048353011600242d388011e8600841ba8393015603141dd8feb043226fa055c4810a620da40ce8f33002e0064075859709ba010421c406d800a01140048a1d139e15d45154045800a00243b18a1d000a148c24087630d2e169c400870b08362852010c045004201b407780aa81fb1c7c39087650dfa111426640ef9ba63294075878301123ff415b800906a61b9c815845301de03f481f8aec81fb12042d38597100213747a184390d7a195c7c640ef8d2e2d1c31a8b4281570114010806d00120d4c3b18b3b166217643dc4045804201b400480ad008a0d7c15b8783194a3ff404480eb0f661dd4373827300e60c1405e80ab06fe06b40778b1505d62e12077c63d0a4603bc57d85f90c6606c438f82911e8e1e9c3ab8353090218f42918765072e128c15a842705bd03be1018bfc808b008403680090ec603bc14680c5015a0112077cfa7053e03f40778ba681fb1a8c1138feb1eea0592077c523090218dc0448697173e11bc34740cf8bb6176457f402180da002401089c506be0adc7fe89cb13a6169c3738801060a3d0c228402180da00241a9837f00420d7c3c18ffd01121ecc3738273060a02ac0a281a302c102ae65280ff0f0602641de408b94420b94508402180da00241a9802105ca27e2036c00500da00240678b3711f20adc1628b4516a2169c1c1880110121c747a187470b6e1af47ee8b2d0cba19642f9801504e60be45778b41011604ac05581808117176c1a9808b09020e6c5ed832b036e049c07780dc819f00140368009019e0adc7d381da819f001403680ad00120d4c06781e1058a0c7c07e85a710021c747a1863304463fac5c44223870a0054139822281fb001407e8bca844700141bf86971002203438e8f430e96060408e83290ee2080c7f58b1c83c300140edc2071605033e002800900da02b41a980cf058a076c2d388010e3a18cc17c8b8905ca2dfa0edc00517960b945de406d800a00241a989ff139e0adc1628a1d145618f4019c52319c63faa004c033001201b40c889d080db01b40c8803280db)))) (q (q (ReplayFast.packedGroup 6 0x4ce0028aaa825700145744127800a2b8208dc0051585046600289a4822700144c64105800a28a207fc005157503f60028bc681df00145ea40e7800a28aa06bc00516a103560028b1c81a71b8440840c5800a060c05d40818102310a061c20918ea3db205fc00514022ebc0c5818514ee2b4c05cc5311ebe0052058c52f0dc21522055c1851569022e36d808b071e1c42045c39f20b5021e002858880db159c145807700da02f42e84085800a071a036c04b00ee10e4239806b0ace019413e828b206201b40588d0080db01dc23d4065800a336a025c01900960a540e6877c80bb14c43bc4049825a1c7438b80be8083010c2988009091e412c2298763003200cc00a808b009214e423b804100ba2b5c06b405d881a2fb2024c009091e010c298904b08a61d8c0198015003228b413f81bd1d59010e002801500862852023c077087d010e0028015006628a400c89bb0012123c002852704fe2b242438459008e28ac2bd89ce8067001400a8009091e006429b820f0ec228ac4dd8009091e14dc3b080051592285200ac04300321d8c00a819100660e0c02e8bdd15fe188412c4043800a00540c880190012123c5818b631736010c5d180770749010e0028baf0bbe1fe41cb4015800a0644004848f00321a8c29b820f0ec22ec400a818e80830064004848f02d223dc0bc88470e720f3c19b8085079100e60028048805700145818baf17361e4c59b4027817a009a00cc009091e005c18f85bf0ace0062014c005169e2f545b48bc480330ecc0358029017a082a00bc009091e005c0028009091e0da40bc80190cae19b40d28049000a27845148a2b143a0f9435e4019800a0024247801900720da40bc802b0082010c031c43506d23ccc0ba833b01f5010e0758049000a27844ff89f105de0192020c1351c2a3e1c26b80ff00be026a015c009091e006401c8209086a0da4015853d071e0f6428785bb09aa0f8c1438063041500e621a83690cea04ec09980fb013205ea00cc009091e010c33a81a50cda00e400bc5312096067400b8019008211da01cc005009200e2021c0bd0012123c21a836904160a1c26b822d01f63ccc02f804280cb00144f08a2913e2104450e406384120da4004848f07b21bc480b85fd20d607140614039800a27844e789ff007228a2013c60708f2009a021c10501fe021a013c005139e046450a4015800a300c00a40098012009c016823504ae12dc2ce8314805b0014021802720b2018c016800903aa0122031c0050086018c013800904ae41644dd89f100ca28ac1d78a1480cb009c00481d50087001401680270632002482c810702d2072c021877d1ebe2c2427d84ff0a020124104838f00ca1fa419e86d30472074a021c005004e0024031825720b227fc50a89f1069a149c0368a2b008618e4179406d800a009c82c800913fe0dd412b89f1025a018c0838a1500da06040548319039605a41c780651f5101b640e871e80c700b40139059053e02aa016cfd1004f0024013902d00c602e40c8802d00da009c3b189e513b62b244d6406d804e00b40c886370112278c4ed85d900d9018e01386e100c502e6016802713ae2d743b18bdd16cd022e4f189e515ae26b2036c9e313b6154c401402d804e0024816802700c60c8401386e1005a1d8c25b80d500ee03bc137808b00da02e406980eb032206f406240d381ce1f62062c0c505de0b742088282818b27b414b89e880db17ac03680c510023d0c2db830103be2ddc5bd846309ba3b42036c5eb1726034c5ce8ba500da16aa077c109108e039e60980fc8117009c03b80d50dc200b43b180ef01ce022a07ec7d902ce044c0a340ef972a2ecc5d38a03160e2e7c23983530782024c1f940e78322035e4fa8a21137e0bbc1b881e280672ecc0198a0281ab0ab401340b9832202e2062cc4b02c9030622f84388173129c4f9406d972613745d2405d973a2f74500402d804e018c01380c5004e01dc137805d0dc20c34004838b0ec614c425b81d900d606742f5820d018209cc0f8802d110a02e4130833104220b8c13a81b30cf219fc2d2402d84e217c47c08f7f0caa00b41bb86c110263d1c0c88349037a03545598a16805b17ac23b84b700da00b4075821d13ee280414b89fa818314c41068407110a405c19880c10fb103562d386ab0a4e2842036c0d300da0fec2d340d3960a17745ce402d81aa00b415882ab1d550176013805d018b01dc23b83670a0a17ba02ec02700ba1dfc19887d9001212dc060c40f0881017601382ad0dc21d8c2988009041a304c80b807704de0e2c0ec840704e209cc2f88f811efe195406080c506a6064402e40c583222eca060c4770bd6288450781bd08ba31da045c191145901765018d6b173d00ce58388e3173d009e0048033000a022c004802700670d7c7b840278066064402e8033004e00144f882ef05220d4c50a800506e2002429385d910061c14400827304fe1c747a18717137616dc1048a2b071e04b405fc63304ce0b5202ec033004e064400280090d2e2854293880306ea200438e8f4300ba28ac7ee86bf0be2195c12d8a0d0b890176002800907a20cc420d81791c362872019c027006600144ff8bfb160500ce0138005001227fc1a986a3009200cc5cd800516fa1f7c400871d0c0900ce00283690d2e0c3414c866f01ce026c1c88ba30a46) (q (ReplayFast.packedGroup 6 0x1b6c068840b023f173423b40d18cda1b6c0688339065e0c5c09981f70579044e4d0818713f504364d48187140504160c28aca81eb131c013405780ae12f425d8d8281bf071c6d684c51e39035e6be8057097e399a06acd9f1de212fc77c408781be1b9c2e6815f063a021c08883b517b1021e0d780a30281019629c81d0806b17d401a40458bea2882010c0210436123a010c48f0cbe1b9c0a482c9028204847fe804500ca0e1c654818b004217b44d689e30bb636fc0a28db88043329434d802080cb062c022848f0bda2702022c6e702920b240a0812106260662016c04502c100a6016810700c617ac0ca877d00ca0c440148627016e091c46580ad19ae3424139809d00ee0354692810d0bee03d40d18d12805300b40328311020e1de428b836500c60ce41c48387058218e40ca80290d4a035c4008c2f01a901960168039820e1de4031802b832200aa016c0650072018c032808711c600b2032c063062206a408f80650f2606b2074c1a50bc607842f186130c3239f2034c5c700d214e47d040e7a03a063404cc183133502162fa85f913a5018e031855b0a2a07b2031c0271fa2155408c831100ca04c4286808480870f0421c40278086039c013809d02f5009e0138193031a044a013c04301ce0264082802705fa19b40bd80e90226041c126818f02ea069c40188090e8e018c3be8843026d03a607382fd031a05ea073c0e701320414021802702860c4c2c3814f0a4603a430e8feb026e204c7a381a70d4a18e40e18bb715e903a607480428287039c04c810502f60d342b881748133010c013853701323d7c2ad4099804e1454021c09902f6009c021855a8133009c04c835f0286350c67d867b016e1b7408280e706a60b940ba4193804e00240034065816e2c6c0324145843e095433b413589fa31f200bd059002d04a60c389a6823306a4077c06d03d9035e03680b7003a035a04cc0ef004d01b604c806d004d02661d980190012041c3be8099091d009e08c81ed028a15540cd800f0336039c01381750a5204dc04a85dd0252050c1aa831f0706091c1c380b7026a0e8c08285eb066608ac65a81dd042e17c430a8caf04d207a46664129863e03a41aa83830d32080c30e8279068a064c082828f0251066e18f869f004d05160a2837f023205d429481ed0aaa0274225831f0dba050c1a3836106ba0eac082813704e61a5c04a85df0406064c1548be2828b07b42aa831f0dba02dc1d54135816e0072074c18f016e2c6a04dc4811c3e077c40988150eca1bf41324039826a066c001402d828a066c093402b82f640840bd8039005a108c27d84fd002a076c074810704da026c126802a805b05ec1ce81e3005a40820f1c185033d078673c860f1cf5077e51b8e1e83b71df400a41d78b5e43220eac14b1aa9023e0498421011e2b2a0e9c2510fe507467e2854c812702440498002839b07340ae81511b5d073675281531b2101ee27e807a83970b3c74c41c7897612f46d941c5831a02ea0e0c5f50bf22d0a0dfc4ff1ad906e607d904a836f416405d40a386be028a08bc4830912045a099c3170d25000e0018aa10322264a001c1b7145e04cc55280030a7613645608b3d0cae2ab454e86970a4e17640dc852d154e40ac17e8c2b072e114c5548a9f1002202409684810f5a1d6421984ca80072a940db8a2f02662abc1c181bf155a17643d9902b04e6114c6d38002837f2abc09984a90bae1ecc815873d04e6114c1c38da7153506e679a8132836f062c4c941b38f7204aa0d8c6dd098d06b60c2817c83530614099418187420c4c0c0419386aa1d241144181898e0c1c18f80ef03d905e60c580ba823f0614093409981320a1c39640b785120a2c00180b701af063c26386dd01ae06248208180816f000c144818f011b1b8c263400380060a2404689d1030a062c55e8a57001206bc065408d85160232055c2f500b2192405b8c82811b1b941b08cfb09520bd42cc85e90ae607042978ac114ea19dc281400380060a2c144808d153606144d5408d85120a2c0018ffd15e210bc05e86070bea1b9c69740038dce176c351828b0512000c05e808d1ffa02ac2f58d2c81570d5c2ed84f920820a844e540038dce0a241398002811b176c35185eb001e334404680ab1391000e1ab85db063a30c429d855108a6000c31c86a70326274c0c5811f030a0adc55f400380061e340bc89c6832720044048f430fd618a42e48c1b0d79047e52c811f207105e610e8b3e81fb06f425481750bba04da077c0fd01de04147c380890a6e064c0a1829106f605e409b834f18660c742eb8131068a1a64073417981de247c08240ef83260dec0a1835f0d2e0d4c0778113003205e409b814f0352176c1cb41a9852220043b482031ee2063a077c19302420dec07780e71bc2206439282a301fb0ee40c740ef8dba050c0c982f10242052417e8141063a365206ac0fd01aa1e4c07741a7820a17640ba41a586fa178c30b861f1e4d068e0ad805483433eec0b74005800a311205dc0050175065600288ae80ab001402a4193800a27c20c7c005139d06260028aee830300145a7417d800a2b9a0bdc00513fd05d60028a1482df00142774169800a13b20b2c005158d05860028b86829f001450e4147800a2b8a0a2c0051735050e00289e08277001451f4137800a26ea09ac0051605) (ReplayFast.packedGroup 6 0x1206ac54d000903162a580048183151c00240bd8a8a001205bc531000902d62978004815b041c744409f8dce001204ec10b0009026679a8004809b062c04240478b221664348402d9bd20012013c7630009008602f804c803b035430f8188800b0014013401580be016c30d4005831602ec00281850039001600a8021098e00b436e831f0c4e0e1c05e80af0c0e0014682402d813e05e403b80c1051605e404c80b7048e027401685eb032a11f468e88cb02be0552016c28b013a00b42f5819508fa3692016c0b702f200a404e80470516060401685eb032a11f475081eb059a390204fc6e701c1027637180f50dc6038421d4099815a02da03fc59b0bc900ce2448052805f04140084025860e1b9c1ad865105260bec34a81f3057d005e06280771ae2009a008c01713b600944fc8011013a2862008c01713b600944fc8011133e0d6c013831300b21b9c50b8ce7074e09cc1c3902b1392114c7f585f7102616047a385c905a500961c9801713b6009c04f818d036d005e0138017142e0094560820506c22864508802f13d61f8c0038125017640941c3821b139100be00b8a170cf600964fc81c513f2005c50b829f0066027a00bc099017600bc4fc8027002e26d40208024802f009c00b809e805f00bc50c80270dce35d46e5802701c2267c29589b50c3a02da017c3530d2e009c29d822100461d8c4f58007133e0a441bd812d0a56061c4fc838909b24094618865706ba28444da80fb0c7a120407b86ad1002201c40587170f5a03743b4870b0e7e1c0416c84cd00fe080c15a832d005e06aa04cc0b51432060c04c40b5816a06344fc40b5804e02d400381af0306267a05ac0270bda060c4f580a3133d02664cf8763004d010682c80408043009c2118021013102ae05a8995030e157204cc0f3004d00e63f180288043009c01c855a8023009c82c80bb1ffa008450c8027194a043c7fe8a2102060d6c0d786e701560c4c2478011074e1204091838703ce274a010c02720b202ec01080a3004e3294087810313da06bc055848f013227ca010c02720b202ec0d7802080af035c340805681af39340778d7a80af015c06b40ef897a393a06dc09f0bb2269c0c38a0081b3176405f40cf8322033c05f40d183361ad2046c11302e901b62f58d8e80c719fc26840499e0a3c3c0b88ee88063055c0ac814b1b150076013801d0322067a00ec027098e1b74095801d004e09cc01880ff1efa034200ec0270362007417683ab025600c407f86e302fa3fac4098f430092046c79d80ef01b101260468165006203fc1bc82f109d604ec0368002803b04ac0468165006203fc00e83250522046c031817d05ca049a00ec049023600c407f81ed00da00740d6404980920ce4095808d02ca00c407f837900c605f418983ab1fd620547a1875d01b201b409d812105aa073c0e181bb0d0a07fa06cc32f0672000c06c81a4809307b401880ff00da3ce4001811b06360e8c1b081a8806300c40d9812a8063036c04681650e5e046c1488031034e203434b837b0ee208044008247016e0e1c36e80230756051c17680488367036c0188e29034d036e018835301b2036c08d4031848e02dc1c3803102f9069e3ef8126811b02340d3818b004d06b600181a9840609e40be85db06fe08920d3c13b02fa01b400185db01b2009c26381a701fe07f40d941a7804e01b41038002834b176c3a08801089229ec353412182420592046c08d004d066e197871283130d0c1e184bf09763672025ccbb19860cfc6604015802a01b4139818905020e1c18d862701a100a6004848e802b108c0258029002906660c28174831309f41408188832715848364135826a014a009c01303263a542628ea6832712f40e540e18a62002453a848e81b30d641ab800280cb27e403289fb01c2009c20d853b14061a6429c80070bea116470f80d91026205c1c686ec81c3009c2938529140212444cd40d98a7603647918f7f01c237c483f853281c328042ab85d481b314ec2a286e11e0e28047bf85570c1101960138539000e123403289830012266c29284810a76280c34c89f90836129204cc12309be026a032c0270a72001c091853b140627ec26f806501362802032c09913f6009c29c80070a76280c02c89d7024a279c2fa86e109be048c0a48f3f093616641b6850b0a1219a46418e151b5e03842e780d900ca01ca06cc62d01b1063e3728d6e829b05ec29c814d0c22103403d417b8a7215442a6840d14d9044e0c28112820b0644082414d8a7205320bac11303222b320b4c03f029e0f4a0b0c16102d23b240638f0882d303f41208ed282c33bcc75e81071dd5053e2968c52829b134c27e861b14e9051629c807b087a06e20a1c3ef218d04de1f7816882670fbc1f0413188d210e208cc4e5087103f61fb843881bf100c21c40d581be035207dc5d701f903b629385a081a304642114033872600ca020c3930081019e28980ec809f013c0eb405980b2018a032c38b04c500ae21590468047034435880230db600ac3368f7314ea053403280fb00ce3ee434587e305ad041e1fe843881a300ac01382fd01a203ce00a855a81a30bf42aa402b81a2018c17e80f3004e1554015877881e703cc06882fd0ab503ce17e80d1020e1552068c53d0cda1b6c11080d1081617340988549026a094c07941318cda))) (q (q (ReplayFast.packedGroup 6 0x25c02584770642003c01f807900b6005409a404b995603d41908317061611dc04e81f9012607d402f807b04a2427407380b101ae02ec128807900961c340e980a50166065c001409d88ee060204bc6890139025620d857680a7025402940719b1205746d1406d813a018e20680d680ab00dc0a881d48077011c05d403780c636ac0568db5016e36c4209840d1b3636842d480551aee00dc01d84011b7900ee0318dab016e104c6cd80551aee00dc0568db5081a36842c28db1007634dc24b81a31b2a01c425d867d1b7d00ee03580bb007601546bb80b700c636ac2068da10826366c6d880ad1b6a00dc2d485851fd2025c3ee829f1f3201b40a1848d09be123c08a40559b62015405d81f502ba365202ac0631b5602dc2098d9b1b6202b46da814900d6015205bc06308ee36aa056c063023e36aa02ac0551a6d01de2f8804f01ee02ec2fa818b018901b608b805280d7057c0004049825a279a000c07700920004655404988ee01ac0a4806d0cfe0124007406d808e051406c842c80d701dc04e40518ce6010a023c04701fd00c623b80fe802701dc080400580d6052401881531a62001400984df0196123c022c0590229004e0a980cd1b120014056840d00d6062c0c180071342004c24784df016e054c04c80451b2204bc0518104800b054c05680cd1b12105c6c6840d1b0e16a42098d850b0a00c4698803b00d6052425b80f502f6134c00280c101c61ed43ea8cdf00a204cc3ad87e10b9501ae0a9806b019a3622035c0ad081a069408384b3002602f420980f30276034c33c84ab090a054c0798149009e01bc159806b00d9041e0a98d94820b06344fd40ad823205240568093085a063c06540ad8b1e11dc0a480ad00be041484e81071a9d04161f481531b0903f61c287fa81cf02dc7d840df99b2342c0ad8d2681b718fc4cd4071826e3e3c0a1406388a6035a024c03f01ae01ec04f80e10176163c0b4858d0b2a1c34084807100c6012206cc70d031102862be80a1021d033e4d4865f1331032609180ca818f005c21840c5830626a204ec47701ad025624180e2810705740ab8d60810310ac7fb404b88ee0384288906d00f61634007867f013a03fc259804b0052020c03d808081071c341ee8ee50f0e0232040c00f01e60eda025c70d0176020404180f5012a012c007409381ea024a04ac0f50b1e024e0798244810712cc06b408182320f74772400f801e053a038c10b195501ae06781bc809f039c0b64033809e0432000c00100ee01c416883d3032600ca027c191030a2b52000c001008f01dc23b4001800203fc07a80c500ee02d4023810b02c61c3476280db009e0412000c0770e1a042c0b18001002203fc082406381b604140c880d88097035c03d80628087027c349400f801e037c093400f801e03f40838eb8801f05c47614001809e01dc2c7804702c603d425b8149008601ac0fd81f10002003c10a83c70e623ecc0b780b10c023c12007c9a1001e26dc04a804a80d7013c0b18077008626842c7804700d6003c4db80a5012a07dc025406b80ee10fc4f681631342011c040823f00d6310a040c1f503ee070c4ee808105de005c4fd40819d3e0cfc74e406b8106058c0238092809f01dc2c7804702c604c402781fb03ee01ac0218081047e310c0418093847a0d74046408180ee058c023858f0262013c0fd81f700d6010c00084b70292003c1fc80a503420f1a035c06b197608fc049406b9cae02040648d0e809f01dc098858f00d6013c0638fd5024d031e03b858f0262013c0358f031d86031c7ea8ee6809f01dc098858f008e058c027808107f20f1419f8ec70c1a3b12027c0770262163c0b0800102ce013c82e814f024e05c60638ee6809f05c419f83c51e2238fc0278d1a82e33c1c1fc8e3d1a32013e007804f042a0f520b3cec71d8a1834761416183e203a2093c14f02e20cfc75a40cd88b211940084047824e011c0af80b50a2201ec07a80cd09a5011e03d80f501ae011c33c84d1024e02d428880cd80ee41b203fc1df0219011e0238321024e02d416181c30bd5011e07a80d700f6011c33f82e909a1011e0858127016a072407f832102ce01fc0b18047011a1a4412f814f02c2126424a8d571ab203346ad40478642059c093810b00fe02d420c84cf0d22011c0da40ad834e06a407e80ac83533a2c0638e92834f3a5474e82411d19053e0a78ec11d6e0334767414f829e3b9416d8f02829f09041ff8ef080670694241815f029d00160198004804b009400240418082001201cc039000905ee0bd8004829b053400241a5990e001209ac1350009014e0298004829f053c002416982d2001203ec07d0009063e0c7800480d301a40024087810e00120a2c1450009067e257800482c7058c002419d8f2e00120cdc26b000906563de80048147028c002407b80f600120c0c1bf000902c6058800482fb1f8c002405d80ba0012045c08b0009034e0698004817302e40024175a0b600120b2cb5b0009006e00d800482b3088400241558c5e0012039c0730009052e6348004828f3294002413b98620012095d0590009049e8258004824b1dfc00241219022001208dc4f30009044e0ce8004821f1f64002410ba09a001207fd02b000903de27b800481eb14e400240f38a5a0012077c53b00090386370800481bb1b6c00240d78aa2) (ReplayFast.packedGroup 5 0x327464a8ca319361f14650400b8076002c00ac031007601d40018087002e027c0b28047002a01b402940138b9a00c2002c09f000a19d402181fb03de03f2002c0050076027c0098015002f000c04f8165008e08140224015802a032a009c0050076002e04f8054800b000c00f809f002e011c030800b02b20f7c20984171f1a004c3c6816b01ca014403e80050d3602d41b080670915001602380610076032c0c580030c0e027c0b280850009007e001809f002e066c02d8f8d0b9a1e347d185e6802f011c040401385120764068400b8006011c215809f02ca00ac01280a6800b027c00584b7008e00542158141014e0c1c06f8005001f02bc063400b80060482002cf5905120dba001c0030076062c001803b008e03bc002804d077201da002c0f5000600ec00580470282001418e81cc8017000c07f809f000a03d401d8047060e028c3578077039a00ac041801f01e2354a002c07300060014144819c800b03d4077812f000601cc04f8ca90026003c7bf8005002e03ec83f80cf0015004e0018073070e03bc7c0850b0a12051c1af809f014629841d4873504b9003e001818b0075001607a8003046e00ea001c00500260034002800301ea00a407780ab001d004e07a8005005203bc019400381ea001401480ef00660014001800d815e00340ef400381ea001401480ef0006003e03f800d823a0002001c00502fe02a407a802900ca1ff44098f47030e10b4006800315920042006c28504120d444cc82e1132e004c02c81c31e6e02341d88128800b0014006800f01ea13ec28285b109561a1c036400f801a001405d80f509f6141465585b1081a12ac2568649081e03d4007400d801a008400280f519560ba42d8840d05360d2a010c00d00b2001405d80f5009e017408182b9027e32ac206800f819a0324038400d809e00340168333065e13ec0bb857d001e001403480f519560ba4010840d0faa035c138828d00790036007800501ea00347d083e70ada158432a80e100c5003e00280f5006e32ac17485b1081a0a6c0078690806f001407a81410fea110c3f6401f81ea141403e84130101001605d804f000a02f400f80f5002a10b200fc0f509f610ac20783df003e0282002c0bb01ea10b406b80050d0200dc0c4830b0281001605d800502ba055c0a880cd01ea357c2078da2800b03d401b8e9d000a103c6a74037831a1194032401d895612c4242806b022100560918036801f003c0668015063a10b400e806f03f200840368fa101c21444074401d83121a042144015829a003e23b80d7012e012c23b8321063a0054216800f007e01e402d81f905da1a0400e8056802b)) (q (ReplayFast.packedGroup 4 0x149c2ec80010176048c0ee809b06a6007a004c00704760042000c0070032004400080091336003c009c003004100062168013000e00646f088131e8e000409c801d0036266a00ec0190022044c01c866a8037006400380110476005e0be8a008027001c35d8012801f08ec50040078032001450180dd023605540028019001e2714011800702b2004402487fe801f000c0088005003228042ec899b001e008c00380dd0036022c0128089004e030c1b189d7005227ec079819b002e11dc1e6801c80531a5c294873b07ad009e142800e804b008c00380050032004420d80cd06b2176434b85290986168c3cd847f09021c6c4fd8173002e03ac0cf400f81ba00140aa8011003226c42ee899b001e14a4261875902362024335401980060064010c0b501c2035200cc18d01760044010812b0032010401381bd0d9226f432289be804300440c389a70d2e200c293880b0042008c00381951e7a2682010c011030e269c40188011e861ff44d4401f93ae161c4fd4017848605d200ac0470171004e1c183751405003e04780db0021002e237841b015e03e42278ab10be205d2002c31d0006027c090809f183e000c002809f02ca003a002c0030026010c0058015013e1a5401d800502ca011c2c187f5058e04f4437860701be021401a81c10122) (ReplayFast.packedGroup 3 0x1000a004c0018015000e00cc04c81950046145c0cc842d005e120420d8009017e1a5c0c28707001500260c88000800f0004006800382f200060028019000210b400b80190006275c00385f500221764293835303b9000e00c80070022000c4fd8521001228042ec823b13360d94092808901da1e443ac8f43101215bc6f04009800205f4216400380060064000842d000e004424185870216266c23b85290476280460786530bae052c1df84050612134418787908003004400c80131402149c0038699083617d470f80011026205c37686ff09720252000c0070bea0064004899b0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26150 : (runProg 6 (evenMask 217) (s26150,get4 s26150 0) p26150).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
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
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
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
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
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
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h39 h56 h64 h68 h72 h79 h80 h84 h102 h103 h108 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s26150 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3873,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1042,(R Z4857 u72 72),Z1042,Z1042⟩,⟨Z1832,Z6139,Z1832,Z1832⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7532 u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4082,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u56 Z1217 56),Z5019,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u45 Z2084 45),Z6582,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3085 124),Z7680,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z488,Z4418,Z488,Z488⟩,⟨(R u124 Z1443 124),Z5458,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2316 109),Z7110,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3337,(R Z7795 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R Z4739 u72 72),(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u29 Z1568 29),(R Z5678 u102 102),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2523 49),Z7338,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3974 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,(R Z4888 u72 72),Z1114,Z1114⟩,⟨(R u109 Z1917 109),Z6247,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7550 u108 108),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4136,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1309,Z5091,Z1309,Z1309⟩,⟨Z2159,(R Z6894 u108 108),Z2159,Z2159⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7707,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u15 Z518 15),Z4516,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5510,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u45 Z2334 45),Z7149,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3463,(R (R Z7826 u64 64) u108 108),Z3463,Z3463⟩⟩,⟨⟨(R u16 Z795 16),(R Z4761 u72 72),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1650,Z5732,Z1650,Z1650⟩,⟨(R u113 Z2557 113),(R Z7369 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4008 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1145,Z4919,Z1145,Z1145⟩,⟨(R u39 Z1984 39),Z6426,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u124 Z2973 124),Z7607,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4183,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1356,Z5117,Z1356,Z1356⟩,⟨Z2203,(R Z7009 u108 108),Z2203,Z2203⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7741 u108 108),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z561 u79 79),Z4550,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1494 93),(R Z5554 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u16 Z2453 16),Z7206,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3527⟩,⟨⟨(R Z907 u20 20),(R Z4813 u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1723,(R Z5802 u102 102),Z1723,Z1723⟩,⟨(R u113 Z2614 113),Z7490,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4044 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1184,Z4992,Z1184,Z1184⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6502,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z3019,Z7652,Z3019,Z3019⟩⟩,⟨⟨(R u65 Z440 65),Z4351,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1407,(R Z5160 u102 102),Z1407,Z1407⟩,⟨Z2247,(R Z7067 u64 64),Z2247,Z2247⟩,⟨(R u124 Z3302 124),(R Z7762 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z594,Z4667,Z594,Z594⟩,⟨(R u93 Z1530 93),Z5602,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2506 113),(R Z7274 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3581⟩,⟨⟨Z982,(R Z4833 u72 72),Z982,Z982⟩,⟨Z1789,Z6054,Z1789,Z1789⟩,⟨Z2769,Z7514,Z2769,Z2769⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3877,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u93 Z1070 93),(R Z4862 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u68 Z1848 68),Z6155,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2838 u103 103) u120 120),Z7536,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z247,Z4095,Z247,Z247⟩,⟨(R u84 Z1232 84),(R Z5024 u102 102),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u109 Z2122 109),(R Z6630 u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3096 124),Z7688,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z498,Z4451,Z498,Z498⟩,⟨(R u84 Z1447 84),(R Z5464 u102 102),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2320 109),Z7123,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3395,(R Z7800 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),(R Z4744 u72 72),(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u93 Z1583 93),Z5701,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2529 49),Z7345,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3979 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1119,(R Z4896 u72 72),Z1119,Z1119⟩,⟨Z1931,Z6350,Z1931,Z1931⟩,⟨(R (R u56 Z2866 56) u64 64),Z7559,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z300,Z4146,Z300,Z300⟩,⟨Z1317,Z5096,Z1317,Z1317⟩,⟨Z2182,Z6950,Z2182,Z2182⟩,⟨(R Z3181 u64 64),(R (R Z7717 u64 64) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z528,Z4526,Z528,Z528⟩,⟨(R u29 Z1473 29),Z5519,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2338 45),(R (R Z7157 u64 64) u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3470,Z7835,Z3470,Z3470⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4767 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1656 u80 80),Z5738,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2578 49),Z7375,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4014 u72 72) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1151,(R Z4957 u102 102),Z1151,Z1151⟩,⟨(R u39 Z1996 39),Z6454,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z2984 124),(R Z7629 u64 64),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u16 Z361 16),Z4314,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1360,Z5138,Z1360,Z1360⟩,⟨(R Z2211 u47 47),(R Z7015 u64 64),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3254,Z7745,Z3254,Z3254⟩⟩,⟨⟨Z565,Z4572,Z565,Z565⟩,⟨(R u29 Z1501 29),Z5572,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2482 u108 108),Z7210,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3533⟩,⟨⟨Z926,(R (R Z4817 u72 72) u102 102),Z926,Z926⟩,⟨Z1736,(R Z5816 u102 102),Z1736,Z1736⟩,⟨Z2628,Z7496,Z2628,Z2628⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4048 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1196,Z5000,Z1196,Z1196⟩,⟨Z2043,Z6538,Z2043,Z2043⟩,⟨(R u124 Z3029 124),(R Z7659 u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z455,Z4366,Z455,Z455⟩,⟨Z1411,Z5186,Z1411,Z1411⟩,⟨Z2255,Z7085,Z2255,Z2255⟩,⟨(R Z3314 u120 120),Z7771,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4691,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1534 93),Z5612,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2510 113),Z7308,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3589⟩,⟨⟨(R u84 Z1019 84),(R Z4839 u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1814 u103 103),Z6078,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2783 u102 102) u120 120),Z7520,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1088 93),(R (R Z4869 u72 72) u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1856,Z6194,Z1856,Z1856⟩,⟨(R u56 Z2844 56),Z7540,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z262,Z4104,Z262,Z262⟩,⟨(R u29 Z1255 29),Z5045,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2144,Z6676,Z2144,Z2144⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7696 u64 64),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z506,(R Z4478 u102 102),Z506,Z506⟩,⟨Z1451,(R Z5476 u102 102),Z1451,Z1451⟩,⟨(R u109 Z2324 109),Z7131,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3417,Z7804,Z3417,Z3417⟩⟩,⟨⟨(R u16 (R u15 Z785 15) 16),(R Z4750 u72 72),(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R Z1604 u79 79),Z5712,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2549 113),Z7349,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3992 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1127,Z4907,Z1127,Z1127⟩,⟨Z1943,Z6368,Z1943,Z1943⟩,⟨(R u113 Z2928 113),Z7588,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u39 Z310 39),(R Z4155 u102 102),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1327,Z5104,Z1327,Z1327⟩,⟨(R Z2186 u108 108),Z6973,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3205,(R Z7729 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z536,Z4531,Z536,Z536⟩,⟨(R u93 Z1485 93),(R Z5533 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2359 109),Z7177,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3493,(R Z7847 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4802 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5746,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2589 49),(R (R Z7382 u64 64) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4023 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1160,(R Z4970 u102 102),Z1160,Z1160⟩,⟨(R (R u39 Z2002 39) u47 47),(R Z6466 u108 108),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u124 Z2988 124),Z7638,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u16 Z368 16),Z4326,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1370,Z5143,Z1370,Z1370⟩,⟨(R Z2236 u108 108),(R Z7030 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3261,(R Z7749 u108 108),Z3261,Z3261⟩⟩,⟨⟨(R u16 Z571 16),(R Z4603 u102 102),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1506 29),Z5580,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7243,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3542⟩,⟨⟨(R Z957 u20 20),(R Z4824 u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1759 u102 102),Z5856,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2713 113),Z7503,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z4062,(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨Z1200,Z5005,Z1200,Z1200⟩,⟨(R u56 Z2047 56),Z6548,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3033 124),Z7663,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z471,Z4378,Z471,Z471⟩,⟨Z1416,Z5430,Z1416,Z1416⟩,⟨(R Z2266 u60 60),Z7089,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3320,(R Z7776 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u16 Z682 16),Z4707,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1554 29),Z5645,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2514 113),Z7312,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3596⟩,⟨⟨(R u84 (R u68 Z1027 68) 84),(R Z4844 u72 72),(R u84 (R u68 Z1027 68) 84),(R u84 (R u68 Z1027 68) 84)⟩,⟨Z1819,(R Z6098 u64 64),Z1819,Z1819⟩,⟨Z2787,(R Z7524 u108 108),Z2787,Z2787⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1101,(R (R Z4875 u72 72) u102 102),Z1101,Z1101⟩,⟨(R Z1865 u108 108),Z6214,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2852 56),Z7544,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z281,Z4119,Z281,Z281⟩,⟨(R u93 Z1292 93),Z5056,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2152,Z6889,Z2152,Z2152⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7703,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z510,Z4506,Z510,Z510⟩,⟨(R u124 Z1455 124),Z5497,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2330 45),(R Z7145 u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3456,(R Z7811 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R u16 Z790 16),(R Z4756 u72 72),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1637,(R Z5719 u102 102),Z1637,Z1637⟩,⟨(R u113 Z2553 113),Z7356,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3999 u72 72),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1137,(R Z4912 u102 102),Z1137,Z1137⟩,⟨Z1948,Z6386,Z1948,Z1948⟩,⟨Z2946,(R Z7598 u108 108),Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4170,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1349,Z5109,Z1349,Z1349⟩,⟨Z2191,(R Z6991 u64 64),Z2191,Z2191⟩,⟨Z3209,Z7735,Z3209,Z3209⟩⟩,⟨⟨Z547,Z4536,Z547,Z547⟩,⟨(R u93 Z1489 93),Z5540,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2409 109),Z7202,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3500⟩,⟨⟨Z901,(R Z4807 u72 72),Z901,Z901⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5781,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2603 113),(R Z7391 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4031 u72 72),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1172,Z4978,Z1172,Z1172⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6486,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨Z3011,(R Z7645 u108 108),Z3011,Z3011⟩⟩,⟨⟨Z406,(R Z4334 u102 102),Z406,Z406⟩,⟨Z1386,Z5152,Z1386,Z1386⟩,⟨(R Z2240 u108 108),Z7049,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3294,Z7754,Z3294,Z3294⟩⟩,⟨⟨(R u16 Z578 16),Z4651,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1510 29),Z5597,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2493 49),Z7249,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3566⟩,⟨⟨(R u84 Z967 84),(R Z4828 u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1763 u102 102),Z6030,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u56 Z2748 56),Z7510,(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3773⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z4075,(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨(R u56 Z1205 56),Z5011,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120),(R Z6574 u108 108),(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R u124 Z3079 124),Z7673,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z480,Z4401,Z480,Z480⟩,⟨(R (R Z1439 u20 20) u60 60),Z5452,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z7093,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3328,Z7785,Z3328,Z3328⟩⟩,⟨⟨(R Z720 u80 80),(R Z4733 u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5654 u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2518 113),(R Z7331 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3617⟩,⟨⟨(R u84 (R u68 Z1032 68) 84),(R (R Z4850 u72 72) u102 102),(R u84 (R u68 Z1032 68) 84),(R u84 (R u68 Z1032 68) 84)⟩,⟨Z1824,Z6118,Z1824,Z1824⟩,⟨(R u56 (R u39 Z2797 39) 56),Z7528,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u29 Z1044 29),(R Z4858 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1835,Z6146,Z1835,Z1835⟩,⟨(R Z2835 u120 120),Z7533,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4087 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u56 Z1221 56),Z5020,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u109 Z2110 109),Z6606,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3087 124),(R Z7681 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z491,Z4426,Z491,Z491⟩,⟨(R u84 Z1444 84),Z5459,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2317 109),Z7113,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3339,(R Z7797 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),(R Z4740 u72 72),(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5691,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2524 49),Z7341,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3975 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1116,(R Z4889 u72 72),Z1116,Z1116⟩,⟨(R (R Z1920 u102 102) u103 103),Z6255,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R (R u56 Z2862 56) u64 64),(R (R Z7551 u64 64) u108 108),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4138,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1311,Z5092,Z1311,Z1311⟩,⟨Z2161,Z6895,Z2161,Z2161⟩,⟨Z3158,(R Z7711 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u15 Z519 15),(R Z4518 u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u29 Z1468 29),(R Z5512 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2335 45),(R Z7151 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3464,(R (R Z7829 u64 64) u108 108),Z3464,Z3464⟩⟩,⟨⟨(R u16 Z796 16),(R Z4762 u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1653 u80 80),Z5733,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2558 113),(R Z7370 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4010 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1146,Z4920,Z1146,Z1146⟩,⟨(R u39 Z1987 39),Z6430,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 Z2975 124),(R Z7611 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u16 Z355 16),Z4184,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1357,Z5122,Z1357,Z1357⟩,⟨Z2205,Z7010,Z2205,Z2205⟩,⟨(R Z3237 u47 47),Z7742,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z562,Z4551,Z562,Z562⟩,⟨(R u93 Z1496 93),(R Z5558 u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2456 u47 47) u64 64),Z7207,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3528⟩,⟨⟨(R u84 Z920 84),(R Z4814 u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1729,(R Z5805 u102 102),Z1729,Z1729⟩,⟨(R u113 Z2615 113),Z7492,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4045 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1187,(R Z4993 u102 102),Z1187,Z1187⟩,⟨(R u39 Z2039 39),Z6534,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R Z3023 u60 60),(R Z7653 u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4352,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1408,Z5178,Z1408,Z1408⟩,⟨Z2249,Z7082,Z2249,Z2249⟩,⟨(R u124 Z3303 124),(R Z7767 u64 64),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u68 Z599 68),Z4671,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u93 Z1531 93),Z5603,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),Z7284,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3582⟩,⟨⟨Z988,(R Z4836 u72 72),Z988,Z988⟩,⟨Z1800,Z6062,Z1800,Z1800⟩,⟨Z2778,(R Z7515 u108 108),Z2778,Z2778⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3878,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1076 93),(R Z4863 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1850,Z6156,Z1850,Z1850⟩,⟨(R Z2839 u103 103),Z7537,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z250,Z4096,Z250,Z250⟩,⟨(R u84 Z1238 84),(R Z5028 u102 102),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2133,(R Z6634 u108 108),Z2133,Z2133⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7689,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z501,Z4462,Z501,Z501⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5468,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2321 109),Z7124,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3401,(R Z7801 u108 108),Z3401,Z3401⟩⟩,⟨⟨(R u16 (R u15 Z782 15) 16),(R Z4745 u72 72),(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R u93 Z1590 93),(R Z5708 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2530 49),(R Z7346 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3644⟩⟩,⟨⟨⟨Z35,(R Z3980 u72 72),Z35,Z35⟩,⟨Z1120,(R Z4897 u72 72),Z1120,Z1120⟩,⟨Z1936,Z6354,Z1936,Z1936⟩,⟨(R u49 Z2895 49),(R Z7560 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u15 Z305 15),Z4147,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1321,Z5097,Z1321,Z1321⟩,⟨(R Z2183 u108 108),Z6951,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3182 u64 64),Z7724,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u15 Z530 15),Z4527,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u29 Z1477 29),Z5520,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2339 45),Z7165,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3473,Z7844,Z3473,Z3473⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4799 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1657 u80 80),Z5741,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2579 49),(R Z7376 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4015 u72 72) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1154,Z4961,Z1154,Z1154⟩,⟨(R (R u39 Z1998 39) u47 47),Z6458,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u124 Z2985 124),(R Z7631 u64 64),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u16 Z362 16),Z4316,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1362,(R Z5139 u102 102),Z1362,Z1362⟩,⟨(R Z2212 u47 47),(R Z7017 u108 108),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3258,Z7746,Z3258,Z3258⟩⟩,⟨⟨(R u16 Z566 16),(R Z4595 u102 102),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1502 29),Z5575,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7213,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3536⟩,⟨⟨Z927,(R Z4819 u72 72),Z927,Z927⟩,⟨Z1737,Z5846,Z1737,Z1737⟩,⟨(R (R Z2652 u20 20) u60 60),Z7497,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3758⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z4050,(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨Z1197,Z5001,Z1197,Z1197⟩,⟨(R u56 Z2044 56),Z6539,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z3030 124),(R Z7660 u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z459,Z4367,Z459,Z459⟩,⟨Z1412,Z5420,Z1412,Z1412⟩,⟨Z2260,Z7086,Z2260,Z2260⟩,⟨Z3317,Z7773,Z3317,Z3317⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4702,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1535 93),(R Z5620 u102 102),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2511 113),Z7309,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3591⟩,⟨⟨(R u84 (R u68 Z1021 68) 84),(R (R Z4840 u72 72) u102 102),(R u84 (R u68 Z1021 68) 84),(R u84 (R u68 Z1021 68) 84)⟩,⟨Z1815,Z6082,Z1815,Z1815⟩,⟨(R (R Z2784 u102 102) u120 120),(R Z7521 u64 64),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1091,(R (R Z4870 u72 72) u102 102),Z1091,Z1091⟩,⟨(R u68 Z1857 68),Z6198,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u56 Z2846 56),Z7541,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z263,Z4114,Z263,Z263⟩,⟨(R u93 Z1281 93),Z5046,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2145,Z6678,Z2145,Z2145⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7697,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z507,(R Z4479 u102 102),Z507,Z507⟩,⟨(R u124 Z1452 124),Z5489,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2326 109),Z7132,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3422,Z7808,Z3422,Z3422⟩⟩,⟨⟨(R u16 (R u15 Z786 15) 16),(R Z4753 u72 72),(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨Z1606,Z5715,Z1606,Z1606⟩,⟨(R u113 Z2550 113),Z7351,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3994 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1131,Z4909,Z1131,Z1131⟩,⟨Z1945,Z6370,Z1945,Z1945⟩,⟨(R u113 Z2934 113),Z7589,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4156 u102 102),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1330,Z5105,Z1330,Z1330⟩,⟨Z2187,Z6974,Z2187,Z2187⟩,⟨Z3206,(R Z7731 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z541,Z4532,Z541,Z541⟩,⟨(R u93 Z1486 93),Z5535,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2361 109),Z7183,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4803 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5752,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2590 49),Z7386,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4025 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1164,Z4973,Z1164,Z1164⟩,⟨Z2030,Z6470,Z2030,Z2030⟩,⟨Z2991,(R Z7642 u64 64),Z2991,Z2991⟩⟩,⟨⟨Z369,Z4327,Z369,Z369⟩,⟨Z1380,Z5146,Z1380,Z1380⟩,⟨(R Z2237 u108 108),Z7039,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3263,(R Z7751 u108 108),Z3263,Z3263⟩⟩,⟨⟨(R u16 Z572 16),(R Z4615 u102 102),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u29 Z1507 29),Z5586,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7244,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3543⟩,⟨⟨(R Z958 u20 20),(R Z4825 u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1760 u102 102),Z5862,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2714 113),Z7504,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z182 68),Z4066,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1201,Z5006,Z1201,Z1201⟩,⟨(R u56 Z2049 56),Z6550,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 Z3034 124),(R Z7666 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z472,Z4382,Z472,Z472⟩,⟨(R (R Z1435 u20 20) u60 60),Z5432,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R Z2267 u60 60),Z7090,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3324,(R Z7779 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R Z696 u13 13),Z4730,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1555 29),Z5646,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2515 113),Z7314,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3613⟩,⟨⟨(R u84 Z1028 84),(R Z4847 u72 72),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1820,Z6102,Z1820,Z1820⟩,⟨(R u56 Z2789 56),Z7525,(R u56 Z2789 56),(R u56 Z2789 56)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1107,(R Z4883 u72 72),Z1107,Z1107⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6218,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2853 56),(R Z7545 u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z290,Z4130,Z290,Z290⟩,⟨(R u93 Z1293 93),Z5088,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2156,Z6891,Z2156,Z2156⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7704 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z511,Z4507,Z511,Z511⟩,⟨(R u84 Z1456 84),Z5501,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2331 45),Z7146,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3458,(R Z7816 u64 64),Z3458,Z3458⟩⟩,⟨⟨(R u16 Z791 16),(R Z4757 u72 72),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1641,(R Z5720 u102 102),Z1641,Z1641⟩,⟨(R u113 Z2554 113),(R Z7361 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4002 u72 72),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1142,Z4914,Z1142,Z1142⟩,⟨Z1949,Z6402,Z1949,Z1949⟩,⟨Z2952,(R Z7604 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4171,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1353,Z5110,Z1353,Z1353⟩,⟨Z2197,Z6993,Z2197,Z2197⟩,⟨Z3211,Z7736,Z3211,Z3211⟩⟩,⟨⟨Z548,Z4546,Z548,Z548⟩,⟨(R u93 Z1490 93),Z5541,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2411 109),Z7203,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3503⟩,⟨⟨(R Z904 u20 20),(R Z4808 u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5782,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2604 113),(R Z7394 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4032 u72 72),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1175,Z4984,Z1175,Z1175⟩,⟨(R u39 Z2034 39),Z6495,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z3012,Z7649,Z3012,Z3012⟩⟩,⟨⟨(R u1 Z408 1),(R Z4336 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1394,Z5155,Z1394,Z1394⟩,⟨Z2243,Z7054,Z2243,Z2243⟩,⟨(R u124 Z3296 124),Z7757,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z581,Z4652,Z581,Z581⟩,⟨(R u93 Z1527 93),Z5598,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2494 49),Z7251,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3572⟩,⟨⟨(R u84 Z969 84),(R (R Z4829 u72 72) u102 102),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1765,Z6034,Z1765,Z1765⟩,⟨(R u56 Z2749 56),(R Z7511 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3793⟩⟩,⟨⟨⟨Z194,Z4078,Z194,Z194⟩,⟨(R u56 Z1210 56),(R Z5012 u102 102),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z6576 u108 108),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z3080 124),Z7674,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z481,Z4402,Z481,Z481⟩,⟨Z1440,Z5453,Z1440,Z1440⟩,⟨(R u109 Z2313 109),(R Z7094 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3331,(R Z7786 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R Z721 u80 80),(R Z4736 u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5656,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2519 113),Z7332,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3619⟩,⟨⟨(R u84 (R u68 Z1034 68) 84),(R Z4852 u72 72),(R u84 (R u68 Z1034 68) 84),(R u84 (R u68 Z1034 68) 84)⟩,⟨Z1826,Z6122,Z1826,Z1826⟩,⟨(R u39 Z2807 39),Z7529,(R u39 Z2807 39),(R u39 Z2807 39)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u29 Z1050 29),(R (R Z4859 u72 72) u102 102),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1845,Z6150,Z1845,Z1845⟩,⟨(R (R Z2836 u103 103) u120 120),Z7534,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4088 u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1228 84),(R Z5022 u102 102),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u109 Z2116 109),Z6610,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3089 124),Z7682,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z496,Z4444,Z496,Z496⟩,⟨Z1445,Z5462,Z1445,Z1445⟩,⟨(R u109 Z2318 109),Z7114,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3341,(R Z7798 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u16 (R u15 Z779 15) 16),(R Z4741 u72 72),(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,⟨(R u93 Z1580 93),Z5692,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2525 49),Z7343,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3976 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1117,(R Z4892 u72 72),Z1117,Z1117⟩,⟨Z1925,(R Z6266 u108 108),Z1925,Z1925⟩,⟨(R (R u56 Z2864 56) u64 64),Z7553,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R Z298 u102 102),Z4142,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1315,(R Z5093 u102 102),Z1315,Z1315⟩,⟨Z2170,Z6903,Z2170,Z2170⟩,⟨(R Z3179 u64 64),(R Z7714 u108 108),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z522,(R Z4519 u102 102),Z522,Z522⟩,⟨(R u29 Z1469 29),Z5514,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2336 45),(R Z7153 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3465,(R (R Z7831 u64 64) u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u16 Z797 16),(R Z4763 u72 72),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1654,Z5736,Z1654,Z1654⟩,⟨Z2574,Z7372,Z2574,Z2574⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4011 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1147,Z4955,Z1147,Z1147⟩,⟨(R u39 Z1989 39),Z6434,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u124 Z2976 124),(R (R Z7617 u64 64) u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z356,Z4186,Z356,Z356⟩,⟨Z1358,Z5127,Z1358,Z1358⟩,⟨Z2209,Z7011,Z2209,Z2209⟩,⟨Z3242,Z7743,Z3242,Z3242⟩⟩,⟨⟨(R Z563 u79 79),Z4552,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1499 93),Z5567,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2469,(R Z7208 u108 108),Z2469,Z2469⟩,Z3530⟩,⟨⟨(R u84 Z922 84),(R Z4815 u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1730,(R Z5809 u102 102),Z1730,Z1730⟩,⟨(R u113 Z2616 113),Z7493,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4046 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1193,Z4996,Z1193,Z1193⟩,⟨(R u56 (R u39 Z2040 39) 56),Z6535,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u124 Z3026 124),Z7655,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4362,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1409,Z5181,Z1409,Z1409⟩,⟨Z2251,Z7083,Z2251,Z2251⟩,⟨Z3306,(R Z7769 u108 108),Z3306,Z3306⟩⟩,⟨⟨(R u68 Z605 68),Z4675,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u93 Z1532 93),Z5606,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2508 113),Z7285,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3585⟩,⟨⟨(R u84 Z1016 84),(R Z4837 u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1811,Z6066,Z1811,Z1811⟩,⟨(R (R Z2781 u102 102) u120 120),Z7516,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1082 93),(R Z4866 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u68 Z1851 68),(R Z6166 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u56 Z2841 56),(R Z7538 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z255,Z4099,Z255,Z255⟩,⟨(R (R Z1251 u72 72) u120 120),Z5041,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2136,Z6654,Z2136,Z2136⟩,⟨(R u124 Z3100 124),(R Z7690 u108 108),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z502,Z4466,Z502,Z502⟩,⟨(R u124 Z1449 124),(R Z5474 u102 102),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2322 109),Z7128,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3403,(R (R Z7802 u64 64) u108 108),Z3403,Z3403⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),(R Z4746 u72 72),(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u93 Z1592 93),Z5710,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2531 49),Z7347,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3990 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1121,(R Z4903 u72 72),Z1121,Z1121⟩,⟨Z1937,Z6362,Z1937,Z1937⟩,⟨(R u113 Z2921 113),Z7568,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4148,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1322,Z5100,Z1322,Z1322⟩,⟨(R Z2184 u108 108),(R Z6952 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3183,Z7725,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z531 15),Z4528,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5527,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2356 109),(R Z7166 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3488,(R Z7845 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4800 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1658 u80 80),Z5742,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2586 49),(R Z7377 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4016 u72 72) u102 102),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1155,Z4964,Z1155,Z1155⟩,⟨(R (R u39 Z1999 39) u47 47),Z6460,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u124 Z2986 124),Z7634,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z363,Z4318,Z363,Z363⟩,⟨Z1368,Z5141,Z1368,Z1368⟩,⟨(R Z2215 u47 47),Z7022,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3259,(R Z7747 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z568,(R Z4599 u102 102),Z568,Z568⟩,⟨(R u29 Z1504 29),Z5576,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7233,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3538⟩,⟨⟨Z934,(R Z4820 u72 72),Z934,Z934⟩,⟨Z1752,Z5852,Z1752,Z1752⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z7500 u64 64),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4051,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1198,Z5002,Z1198,Z1198⟩,⟨Z2045,(R Z6542 u108 108),Z2045,Z2045⟩,⟨(R u124 Z3031 124),Z7661,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z465,Z4370,Z465,Z465⟩,⟨Z1413,Z5424,Z1413,Z1413⟩,⟨(R Z2263 u60 60),Z7087,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3318,Z7774,Z3318,Z3318⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4703,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1536 93),(R Z5624 u102 102),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2512 113),Z7310,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3594⟩,⟨⟨(R u84 (R u68 Z1023 68) 84),(R Z4842 u72 72),(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨(R Z1817 u103 103),Z6086,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2785 u102 102),Z7522,(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,(R (R Z4871 u72 72) u102 102),Z1095,Z1095⟩,⟨(R u68 Z1860 68),Z6202,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u56 Z2847 56),Z7542,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z267,Z4115,Z267,Z267⟩,⟨(R u93 Z1286 93),Z5049,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2150,Z6884,Z2150,Z2150⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z7698 u108 108),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z508,Z4494,Z508,Z508⟩,⟨(R u84 Z1453 84),Z5493,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2328 109),Z7133,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3427,Z7809,Z3427,Z3427⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),(R Z4754 u72 72),(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u16 Z1623 16),Z5716,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2551 113),(R Z7352 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3996 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1132,Z4910,Z1132,Z1132⟩,⟨Z1946,Z6378,Z1946,Z1946⟩,⟨(R u113 Z2939 113),(R Z7590 u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4167,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1332,(R Z5106 u102 102),Z1332,Z1332⟩,⟨(R Z2188 u108 108),Z6977,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3207,Z7733,Z3207,Z3207⟩⟩,⟨⟨Z542,Z4534,Z542,Z542⟩,⟨(R u93 Z1487 93),Z5536,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2362 109),Z7185,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3496⟩,⟨⟨Z883,(R (R Z4804 u72 72) u102 102),Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5756 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2591 49),(R Z7387 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4028 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1167,Z4974,Z1167,Z1167⟩,⟨(R u39 Z2031 39),Z6474,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2997,Z7643,Z2997,Z2997⟩⟩,⟨⟨(R u16 Z373 16),Z4328,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1381,Z5147,Z1381,Z1381⟩,⟨(R Z2238 u108 108),Z7041,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3291 124),(R Z7752 u108 108),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z575,(R Z4616 u102 102),Z575,Z575⟩,⟨(R u29 Z1508 29),Z5593,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2490 49),(R Z7247 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3563⟩,⟨⟨(R Z959 u20 20),(R Z4826 u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1761 u102 102),Z5868,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2731,(R Z7505 u108 108),Z2731,Z2731⟩,Z3763⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z4070,(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1203,Z5007,Z1203,Z1203⟩,⟨(R u56 Z2050 56),Z6554,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z3035 124),(R Z7671 u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z475,(R Z4386 u102 102),Z475,Z475⟩,⟨(R (R Z1437 u20 20) u60 60),Z5436,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R Z2268 u60 60),Z7091,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3325,(R Z7780 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R Z718 u80 80),Z4731,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5652,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2516 113),Z7318,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3614⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),(R Z4848 u72 72),(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨Z1821,Z6106,Z1821,Z1821⟩,⟨(R u56 (R u39 Z2795 39) 56),Z7526,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3935,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1108,(R Z4884 u72 72),Z1108,Z1108⟩,⟨(R u45 Z1879 45),Z6242,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u56 Z2856 56),(R Z7546 u108 108),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z294 u72 72),Z4132,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1304,Z5089,Z1304,Z1304⟩,⟨Z2157,Z6892,Z2157,Z2157⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7705 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z512,Z4510,Z512,Z512⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5502,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2332 45),Z7147,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3460,(R Z7821 u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u16 Z792 16),(R Z4758 u72 72),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1643,(R Z5723 u102 102),Z1643,Z1643⟩,⟨(R u113 Z2555 113),Z7362,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4006 u72 72),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1143,Z4915,Z1143,Z1143⟩,⟨Z1950,Z6410,Z1950,Z1950⟩,⟨Z2965,(R Z7605 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4172,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1354,Z5113,Z1354,Z1354⟩,⟨Z2198,(R Z6994 u108 108),Z2198,Z2198⟩,⟨(R (R Z3232 u47 47) u64 64),Z7738,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z559 u79 79),Z4547,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1491 93),Z5546,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2420 109),Z7204,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3505⟩,⟨⟨(R Z905 u20 20),(R Z4811 u72 72),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5797 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2612 113),(R Z7396 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4042 u72 72),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1178,Z4986,Z1178,Z1178⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6496,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z3016,Z7650,Z3016,Z3016⟩⟩,⟨⟨(R Z429 u13 13),Z4348,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1396,Z5156,Z1396,Z1396⟩,⟨Z2244,Z7056,Z2244,Z2244⟩,⟨(R u124 Z3297 124),(R Z7758 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u16 Z584 16),Z4654,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1528 93),(R Z5599 u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2496 49),(R Z7256 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3575⟩,⟨⟨Z979,(R Z4831 u72 72),Z979,Z979⟩,⟨(R u39 Z1770 39),Z6046,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u56 Z2750 56),Z7512,(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4079,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u56 Z1211 56),Z5015,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),Z6578,(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨(R u124 Z3082 124),Z7678,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z483,Z4403,Z483,Z483⟩,⟨(R u84 Z1441 84),Z5454,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2314 109),Z7095,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3333,Z7789,Z3333,Z3333⟩⟩,⟨⟨Z722,(R Z4737 u72 72),Z722,Z722⟩,⟨(R u29 Z1566 29),Z5658,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2521 113),Z7334,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3620⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),(R Z4853 u72 72),(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨Z1829,Z6130,Z1829,Z1829⟩,⟨Z2828,(R Z7530 u64 64),Z2828,Z2828⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3876,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u29 Z1051 29),(R Z4861 u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1847,Z6154,Z1847,Z1847⟩,⟨(R (R Z2837 u103 103) u120 120),Z7535,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z244,Z4094,Z244,Z244⟩,⟨Z1229,(R Z5023 u102 102),Z1229,Z1229⟩,⟨(R u109 Z2121 109),Z6614,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3091 124),(R Z7684 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z497,Z4450,Z497,Z497⟩,⟨(R u124 Z1446 124),Z5463,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2319 109),(R Z7117 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3373,(R Z7799 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),(R (R Z4742 u72 72) u102 102),(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u93 Z1581 93),Z5700,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2526 49),Z7344,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3978 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1118,(R Z4893 u72 72),Z1118,Z1118⟩,⟨Z1930,Z6274,Z1930,Z1930⟩,⟨(R (R u56 Z2865 56) u64 64),Z7558,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4143,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1316,Z5095,Z1316,Z1316⟩,⟨Z2179,Z6949,Z2179,Z2179⟩,⟨(R Z3180 u64 64),(R Z7716 u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4520 u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u29 Z1470 29),Z5516,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2337 45),(R Z7154 u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3467,Z7833,Z3467,Z3467⟩⟩,⟨⟨(R u16 Z803 16),(R Z4766 u72 72),(R u16 Z803 16),(R u16 Z803 16)⟩,⟨(R Z1655 u80 80),Z5737,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2577 49),Z7373,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4012 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1148,Z4956,Z1148,Z1148⟩,⟨(R u39 Z1990 39),Z6450,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u124 Z2983 124),Z7625,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z357,Z4187,Z357,Z357⟩,⟨Z1359,Z5133,Z1359,Z1359⟩,⟨(R Z2210 u47 47),Z7012,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3246,Z7744,Z3246,Z3246⟩⟩,⟨⟨(R Z564 u79 79),Z4571,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1500,Z5571,Z1500,Z1500⟩,⟨Z2475,Z7209,Z2475,Z2475⟩,Z3531⟩,⟨⟨(R u84 Z924 84),(R Z4816 u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1735,(R Z5810 u102 102),Z1735,Z1735⟩,⟨(R u113 Z2617 113),(R Z7494 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4047 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1195,Z4997,Z1195,Z1195⟩,⟨(R u56 Z2042 56),Z6536,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z3028 124),Z7658,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4364,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1410,Z5185,Z1410,Z1410⟩,⟨Z2253,Z7084,Z2253,Z2253⟩,⟨(R u124 Z3309 124),Z7770,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4687,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1533 93),Z5607,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2509 113),Z7307,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3586⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),(R Z4838 u72 72),(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨(R Z1813 u103 103),Z6070,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2782 u120 120),Z7517,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1083 93),(R Z4867 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u68 Z1854 68),Z6186,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u56 Z2843 56),(R Z7539 u108 108),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z261,Z4103,Z261,Z261⟩,⟨Z1254,Z5042,Z1254,Z1254⟩,⟨Z2138,Z6674,Z2138,Z2138⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7691,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z504,Z4467,Z504,Z504⟩,⟨(R u84 Z1450 84),(R Z5475 u102 102),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2323 109),Z7129,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3413,Z7803,Z3413,Z3413⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),(R Z4749 u72 72),(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u93 Z1594 93),Z5711,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2532 49),Z7348,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3991 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1122,Z4906,Z1122,Z1122⟩,⟨Z1940,Z6366,Z1940,Z1940⟩,⟨(R u113 Z2927 113),(R Z7577 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4150,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨Z1323,Z5101,Z1323,Z1323⟩,⟨(R Z2185 u108 108),Z6954,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3195,(R Z7726 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z532,Z4530,Z532,Z532⟩,⟨(R u93 Z1484 93),Z5530,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2358 109),(R Z7169 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3489,Z7846,Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4801 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5745,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2588 49),(R Z7379 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4022 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1158,Z4969,Z1158,Z1158⟩,⟨(R (R u39 Z2001 39) u47 47),Z6462,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u124 Z2987 124),(R Z7636 u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u16 Z367 16),Z4322,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1369,Z5142,Z1369,Z1369⟩,⟨Z2235,Z7029,Z2235,Z2235⟩,⟨Z3260,(R Z7748 u108 108),Z3260,Z3260⟩⟩,⟨⟨Z569,(R Z4602 u102 102),Z569,Z569⟩,⟨(R u29 Z1505 29),Z5579,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2485 u80 80),Z7240,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3540⟩,⟨⟨Z936,(R Z4821 u72 72),Z936,Z936⟩,⟨Z1753,Z5855,Z1753,Z1753⟩,⟨(R u113 Z2708 113),Z7502,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z4052,(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1199,(R Z5003 u102 102),Z1199,Z1199⟩,⟨(R u56 Z2046 56),Z6546,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 Z3032 124),Z7662,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z469,Z4374,Z469,Z469⟩,⟨Z1414,Z5426,Z1414,Z1414⟩,⟨(R Z2265 u60 60),(R Z7088 u108 108),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3319,(R Z7775 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z671,Z4706,Z671,Z671⟩,⟨Z1553,Z5637,Z1553,Z1553⟩,⟨(R u113 Z2513 113),Z7311,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3595⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),(R Z4843 u72 72),(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨Z1818,Z6090,Z1818,Z1818⟩,⟨(R (R Z2786 u102 102) u120 120),Z7523,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3884,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1096,(R (R Z4874 u72 72) u102 102),Z1096,Z1096⟩,⟨(R u68 Z1863 68),(R Z6206 u108 108),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u56 Z2850 56),Z7543,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z269,Z4118,Z269,Z269⟩,⟨(R u93 Z1287 93),Z5050,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2151,Z6887,Z2151,Z2151⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7699,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z509,Z4495,Z509,Z509⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5494,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2329,(R Z7136 u64 64),Z2329,Z2329⟩,⟨Z3430,Z7810,Z3430,Z3430⟩⟩,⟨⟨(R u16 Z788 16),(R Z4755 u72 72),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R Z1628 u64 64),(R Z5718 u102 102),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2552 113),Z7353,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3998 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1133,Z4911,Z1133,Z1133⟩,⟨Z1947,Z6382,Z1947,Z1947⟩,⟨Z2942,(R Z7596 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4168,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1343,Z5108,Z1343,Z1343⟩,⟨Z2189,Z6987,Z2189,Z2189⟩,⟨Z3208,(R Z7734 u108 108),Z3208,Z3208⟩⟩,⟨⟨Z546,Z4535,Z546,Z546⟩,⟨(R u93 Z1488 93),Z5537,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2365 109),(R Z7187 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3498⟩,⟨⟨Z900,(R Z4806 u72 72),Z900,Z900⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5759 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2602 113),Z7390,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4030 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1169,Z4977,Z1169,Z1169⟩,⟨(R u39 Z2032 39),Z6478,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2999,Z7644,Z2999,Z2999⟩⟩,⟨⟨(R Z376 u4 4),Z4330,(R Z376 u4 4),(R Z376 u4 4)⟩,⟨Z1383,(R Z5148 u102 102),Z1383,Z1383⟩,⟨(R Z2239 u108 108),Z7048,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3293,(R (R Z7753 u64 64) u108 108),Z3293,Z3293⟩⟩,⟨⟨(R u16 Z577 16),(R Z4619 u102 102),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1509 29),Z5596,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2492 49),Z7248,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3564⟩,⟨⟨(R Z960 u20 20),(R Z4827 u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1762,Z5935,Z1762,Z1762⟩,⟨Z2734,Z7507,Z2734,Z2734⟩,Z3767⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z4074,(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1204,Z5010,Z1204,Z1204⟩,⟨(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120),(R Z6566 u64 64),(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z3051,(R (R Z7672 u64 64) u108 108),Z3051,Z3051⟩⟩,⟨⟨Z478,(R Z4388 u102 102),Z478,Z478⟩,⟨(R (R Z1438 u20 20) u60 60),Z5449,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u45 Z2299 45),Z7092,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3326,(R (R Z7781 u64 64) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R Z719 u80 80),Z4732,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1557 29),Z5653,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2517 113),(R Z7319 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3615⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),(R Z4849 u72 72),(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨Z1823,Z6114,Z1823,Z1823⟩,⟨(R u56 Z2796 56),Z7527,(R u56 Z2796 56),(R u56 Z2796 56)⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3973 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1111,(R Z4887 u72 72),Z1111,Z1111⟩,⟨(R u45 Z1880 45),Z6246,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u56 Z2859 56),(R Z7547 u108 108),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4134,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1307,Z5090,Z1307,Z1307⟩,⟨Z2158,Z6893,Z2158,Z2158⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7706,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u15 Z513 15),Z4514,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u124 Z1458 124),Z5509,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2333 45),Z7148,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3462,(R Z7825 u108 108),Z3462,Z3462⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4759 u72 72) u102 102),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1647,(R Z5724 u102 102),Z1647,Z1647⟩,⟨(R u113 Z2556 113),Z7364,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4007 u72 72),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1144,Z4916,Z1144,Z1144⟩,⟨(R u39 Z1983 39),Z6418,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2970 u60 60),Z7606,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4182,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1355,Z5114,Z1355,Z1355⟩,⟨Z2199,Z6995,Z2199,Z2199⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7740 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R Z560 u79 79),Z4548,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1493 93),Z5550,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2435,Z7205,Z2435,Z2435⟩,Z3506⟩,⟨⟨(R Z906 u20 20),(R Z4812 u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1712,(R Z5800 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2613 113),(R Z7397 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4043 u72 72),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1180,Z4991,Z1180,Z1180⟩,⟨(R u39 Z2037 39),Z6500,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z3018,(R Z7651 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z434 65),Z4350,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1406,(R Z5159 u102 102),Z1406,Z1406⟩,⟨Z2246,Z7057,Z2246,Z2246⟩,⟨Z3300,Z7761,Z3300,Z3300⟩⟩,⟨⟨(R u68 Z593 68),Z4655,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u93 Z1529 93),Z5601,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2505 49),(R Z7265 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3578⟩,⟨⟨Z980,(R Z4832 u72 72),Z980,Z980⟩,⟨(R u39 Z1782 39),Z6050,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨Z2754,Z7513,Z2754,Z2754⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4080,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u56 Z1216 56),Z5016,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2083,Z6580,Z2083,Z2083⟩,⟨(R u124 Z3083 124),Z7679,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z486,Z4414,Z486,Z486⟩,⟨Z1442,(R Z5455 u102 102),Z1442,Z1442⟩,⟨(R u109 Z2315 109),Z7107,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3335,(R Z7790 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R Z4738 u72 72),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5675 u102 102),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨Z2522,(R Z7336 u108 108),Z2522,Z2522⟩,Z3632⟩,⟨⟨(R u84 Z1037 84),(R Z4854 u72 72),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1830,Z6138,Z1830,Z1830⟩,⟨Z2831,Z7531,Z2831,Z2831⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26150 ok26150)
